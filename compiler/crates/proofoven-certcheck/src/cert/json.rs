use super::types::{RejectReason, MAX_JSON_BYTES, MAX_JSON_DEPTH};
use std::borrow::Cow;
use std::collections::BTreeSet;

/// Key set optimized for typical small JSON objects while staying O(log n) for large ones.
enum KeySet<'a> {
    Small(Vec<Cow<'a, str>>),
    Large(BTreeSet<Cow<'a, str>>),
}

impl<'a> KeySet<'a> {
    fn new() -> Self {
        KeySet::Small(Vec::new())
    }

    fn insert(&mut self, key: Cow<'a, str>) -> Result<(), Cow<'a, str>> {
        match self {
            KeySet::Small(vec) => {
                if vec.iter().any(|existing| existing.as_ref() == key.as_ref()) {
                    return Err(key);
                }
                if vec.len() >= 32 {
                    let mut set: BTreeSet<Cow<'a, str>> = vec.drain(..).collect();
                    set.insert(key);
                    *self = KeySet::Large(set);
                } else {
                    vec.push(key);
                }
                Ok(())
            }
            KeySet::Large(set) => {
                if set.contains(key.as_ref()) {
                    Err(key)
                } else {
                    set.insert(key);
                    Ok(())
                }
            }
        }
    }
}

enum ScanFrame<'a> {
    Object(KeySet<'a>),
    Array,
}

struct StrictJsonScanner<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> StrictJsonScanner<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, RejectReason> {
        if self.pos + 4 > self.bytes.len() {
            return Err(RejectReason::MalformedJson {
                detail: format!("truncated \\u escape at byte offset {}", self.pos),
            });
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let b = self.bytes[self.pos + i];
            let digit = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => {
                    return Err(RejectReason::MalformedJson {
                        detail: format!(
                            "invalid hex digit 0x{:02x} in \\u escape at byte offset {}",
                            b,
                            self.pos + i
                        ),
                    });
                }
            };
            val = (val << 4) | digit;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<Cow<'a, str>, RejectReason> {
        if self.peek() != Some(b'"') {
            return Err(RejectReason::MalformedJson {
                detail: format!("expected '\"' at byte offset {}", self.pos),
            });
        }
        self.pos += 1;
        let start = self.pos;

        // Zero-copy fast path for strings without escape sequences.
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                let s = &self.src[start..self.pos];
                self.pos += 1;
                return Ok(Cow::Borrowed(s));
            }
            if b == b'\\' {
                break;
            }
            if b < 0x20 {
                return Err(RejectReason::MalformedJson {
                    detail: format!(
                        "unescaped control character 0x{:02x} in JSON string at byte offset {}",
                        b, self.pos
                    ),
                });
            }
            self.pos += 1;
        }

        if self.pos >= self.bytes.len() {
            return Err(RejectReason::MalformedJson {
                detail: "unterminated JSON string".to_string(),
            });
        }

        // Slow path: decode escape sequences so e.g. `"a"` and `"\u0061"` collide identically.
        let mut out = String::from(&self.src[start..self.pos]);
        let mut chunk_start = self.pos;

        loop {
            let Some(&b) = self.bytes.get(self.pos) else {
                return Err(RejectReason::MalformedJson {
                    detail: "unterminated JSON string".to_string(),
                });
            };
            if b == b'"' {
                out.push_str(&self.src[chunk_start..self.pos]);
                self.pos += 1;
                return Ok(Cow::Owned(out));
            }
            if b < 0x20 {
                return Err(RejectReason::MalformedJson {
                    detail: format!(
                        "unescaped control character 0x{:02x} in JSON string at byte offset {}",
                        b, self.pos
                    ),
                });
            }
            if b != b'\\' {
                self.pos += 1;
                continue;
            }

            out.push_str(&self.src[chunk_start..self.pos]);
            self.pos += 1;
            let esc = self.peek().ok_or_else(|| RejectReason::MalformedJson {
                detail: "unterminated escape sequence in JSON string".to_string(),
            })?;
            self.pos += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{0008}'),
                b'f' => out.push('\u{000C}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    let code = self.parse_hex4()?;
                    if (0xD800..=0xDBFF).contains(&code) {
                        if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                            return Err(RejectReason::MalformedJson {
                                detail: format!(
                                    "unpaired high UTF-16 surrogate 0x{:04x} at byte offset {}",
                                    code, self.pos
                                ),
                            });
                        }
                        self.pos += 2;
                        let lo = self.parse_hex4()?;
                        if !(0xDC00..=0xDFFF).contains(&lo) {
                            return Err(RejectReason::MalformedJson {
                                detail: format!(
                                    "invalid low UTF-16 surrogate 0x{:04x} at byte offset {}",
                                    lo, self.pos
                                ),
                            });
                        }
                        let cp =
                            0x10000 + (((code as u32) - 0xD800) << 10) + ((lo as u32) - 0xDC00);
                        let ch = char::from_u32(cp).ok_or_else(|| RejectReason::MalformedJson {
                            detail: format!("invalid Unicode scalar value 0x{:x}", cp),
                        })?;
                        out.push(ch);
                    } else if (0xDC00..=0xDFFF).contains(&code) {
                        return Err(RejectReason::MalformedJson {
                            detail: format!(
                                "lone low UTF-16 surrogate 0x{:04x} at byte offset {}",
                                code, self.pos
                            ),
                        });
                    } else {
                        let ch = char::from_u32(code as u32).ok_or_else(|| {
                            RejectReason::MalformedJson {
                                detail: format!("invalid Unicode scalar value 0x{:x}", code),
                            }
                        })?;
                        out.push(ch);
                    }
                }
                other => {
                    return Err(RejectReason::MalformedJson {
                        detail: format!(
                            "invalid JSON escape \\0x{:02x} at byte offset {}",
                            other, self.pos
                        ),
                    });
                }
            }
            chunk_start = self.pos;
        }
    }

    fn parse_object_key(&mut self) -> Result<Cow<'a, str>, RejectReason> {
        if self.peek() != Some(b'"') {
            return Err(RejectReason::MalformedJson {
                detail: format!("expected JSON object key string at byte offset {}", self.pos),
            });
        }
        let key = self.parse_string()?;
        self.skip_ws();
        if self.peek() != Some(b':') {
            return Err(RejectReason::MalformedJson {
                detail: format!(
                    "expected ':' after JSON object key at byte offset {}",
                    self.pos
                ),
            });
        }
        self.pos += 1;
        Ok(key)
    }

    fn parse_literal(&mut self, lit: &[u8]) -> Result<(), RejectReason> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(RejectReason::MalformedJson {
                detail: format!("invalid JSON literal at byte offset {}", self.pos),
            })
        }
    }

    fn parse_number(&mut self) -> Result<(), RejectReason> {
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(RejectReason::MalformedJson {
                    detail: format!("invalid JSON number at byte offset {}", self.pos),
                });
            }
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(RejectReason::MalformedJson {
                    detail: format!("expected digit after '.' at byte offset {}", self.pos),
                });
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(RejectReason::MalformedJson {
                    detail: format!("expected exponent digit at byte offset {}", self.pos),
                });
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(())
    }
}

/// Iterative, `#![forbid(unsafe_code)]` strict RFC 8259 JSON pre-scanner enforcing:
/// - raw payload size `<= MAX_JSON_BYTES` (16 MiB),
/// - raw container nesting depth `<= MAX_JSON_DEPTH` (128),
/// - zero duplicate object keys at any nesting level (post-escape decoding),
/// - zero trailing non-whitespace bytes after the root JSON value.
pub(crate) fn prescan_strict_json(json: &str) -> Result<(), RejectReason> {
    if json.len() > MAX_JSON_BYTES {
        return Err(RejectReason::ResourceLimitExceeded {
            resource: "max_json_bytes".to_string(),
            actual: json.len() as u64,
            limit: MAX_JSON_BYTES as u64,
        });
    }

    let mut sc = StrictJsonScanner::new(json);
    let mut stack: Vec<ScanFrame<'_>> = Vec::with_capacity(16);

    'parse_value: loop {
        sc.skip_ws();
        let b = sc.peek().ok_or_else(|| RejectReason::MalformedJson {
            detail: "unexpected end of JSON input while expecting value".to_string(),
        })?;

        match b {
            b'{' => {
                sc.pos += 1;
                let next_depth = stack.len() + 1;
                if next_depth > MAX_JSON_DEPTH {
                    return Err(RejectReason::ResourceLimitExceeded {
                        resource: "max_json_depth".to_string(),
                        actual: next_depth as u64,
                        limit: MAX_JSON_DEPTH as u64,
                    });
                }
                sc.skip_ws();
                if sc.peek() == Some(b'}') {
                    sc.pos += 1;
                } else {
                    let mut keys = KeySet::new();
                    let key = sc.parse_object_key()?;
                    let _ = keys.insert(key);
                    stack.push(ScanFrame::Object(keys));
                    continue 'parse_value;
                }
            }
            b'[' => {
                sc.pos += 1;
                let next_depth = stack.len() + 1;
                if next_depth > MAX_JSON_DEPTH {
                    return Err(RejectReason::ResourceLimitExceeded {
                        resource: "max_json_depth".to_string(),
                        actual: next_depth as u64,
                        limit: MAX_JSON_DEPTH as u64,
                    });
                }
                sc.skip_ws();
                if sc.peek() == Some(b']') {
                    sc.pos += 1;
                } else {
                    stack.push(ScanFrame::Array);
                    continue 'parse_value;
                }
            }
            b'"' => {
                sc.parse_string()?;
            }
            b't' => sc.parse_literal(b"true")?,
            b'f' => sc.parse_literal(b"false")?,
            b'n' => sc.parse_literal(b"null")?,
            b'-' | b'0'..=b'9' => sc.parse_number()?,
            other => {
                return Err(RejectReason::MalformedJson {
                    detail: format!(
                        "unexpected byte 0x{:02x} at offset {} while expecting JSON value",
                        other, sc.pos
                    ),
                });
            }
        }

        loop {
            let Some(top) = stack.last_mut() else {
                sc.skip_ws();
                if sc.pos != sc.bytes.len() {
                    return Err(RejectReason::MalformedJson {
                        detail: format!(
                            "trailing non-whitespace bytes after root JSON value at offset {}",
                            sc.pos
                        ),
                    });
                }
                return Ok(());
            };

            sc.skip_ws();
            let b = sc.peek().ok_or_else(|| RejectReason::MalformedJson {
                detail: "unexpected end of JSON input inside container".to_string(),
            })?;

            match top {
                ScanFrame::Object(keys) => match b {
                    b',' => {
                        sc.pos += 1;
                        sc.skip_ws();
                        let key = sc.parse_object_key()?;
                        if let Err(dup) = keys.insert(key) {
                            return Err(RejectReason::DuplicateJsonKey {
                                key: dup.into_owned(),
                            });
                        }
                        continue 'parse_value;
                    }
                    b'}' => {
                        sc.pos += 1;
                        stack.pop();
                    }
                    other => {
                        return Err(RejectReason::MalformedJson {
                            detail: format!(
                                "expected ',' or '}}' in JSON object at offset {}, found 0x{:02x}",
                                sc.pos, other
                            ),
                        });
                    }
                },
                ScanFrame::Array => match b {
                    b',' => {
                        sc.pos += 1;
                        continue 'parse_value;
                    }
                    b']' => {
                        sc.pos += 1;
                        stack.pop();
                    }
                    other => {
                        return Err(RejectReason::MalformedJson {
                            detail: format!(
                                "expected ',' or ']' in JSON array at offset {}, found 0x{:02x}",
                                sc.pos, other
                            ),
                        });
                    }
                },
            }
        }
    }
}
