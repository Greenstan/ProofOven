use proofoven_eval::TraceEvent;

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

fn parse_kv<'a>(detail: &'a str, key: &str) -> Option<&'a str> {
    let prefix = format!("{key}=");
    for tok in detail.split_whitespace() {
        if let Some(val) = tok.strip_prefix(&prefix) {
            return Some(val);
        }
    }
    None
}

fn parse_u32_hex(tok: &str) -> Option<u32> {
    let stripped = tok
        .strip_prefix("0x")
        .or_else(|| tok.strip_prefix("0X"))
        .unwrap_or(tok);
    u32::from_str_radix(stripped, 16).ok()
}

fn parse_state_words(raw: &str) -> Option<[u32; 8]> {
    let inner = raw.strip_prefix('[')?.strip_suffix(']')?;
    let mut words = [0u32; 8];
    let mut count = 0usize;
    for part in inner.split(',') {
        if count >= 8 {
            return None;
        }
        words[count] = parse_u32_hex(part.trim())?;
        count += 1;
    }
    if count == 8 { Some(words) } else { None }
}

fn format_digest_hex(words: &[u32; 8]) -> String {
    let mut s = String::with_capacity(64);
    for w in words {
        s.push_str(&format!("{w:08x}"));
    }
    s
}

/// Extract and format genuine runtime primitive subcomponent trace events emitted
/// by `proofoven-eval` when `opts.trace_into_primitives == true` (`R3-CLI-06`).
///
/// Never scans source text or fabricates rounds for dead branches or string literals.
pub(super) fn extract_runtime_primitive_trace(trace: &[TraceEvent]) -> Vec<TraceEvent> {
    let mut out = Vec::new();
    let mut step = 0usize;
    let mut sha_state = SHA256_IV;
    let mut sha_prev_block: Option<u64> = None;
    let mut sha_w_preview: Vec<String> = Vec::new();
    let mut sha_active = false;
    let mut sha_last_round_words: Option<[u32; 8]> = None;

    let flush_sha_block =
        |sha_state: &mut [u32; 8],
         last_words: &mut Option<[u32; 8]>,
         out: &mut Vec<TraceEvent>,
         step: &mut usize,
         emit_digest: bool| {
            if let Some(lw) = last_words.take() {
                for i in 0..8 {
                    sha_state[i] = sha_state[i].wrapping_add(lw[i]);
                }
                if emit_digest {
                    *step += 1;
                    out.push(TraceEvent {
                        step: *step,
                        round: 64,
                        party: Some("SHA256".to_string()),
                        kind: "sha256.digest".to_string(),
                        detail: format!("digest=0x{}", format_digest_hex(sha_state)),
                    });
                }
            }
        };

    for ev in trace {
        match ev.kind.as_str() {
            "primitive.sha256.round" => {
                let blk = parse_kv(&ev.detail, "block")
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(0);
                let r = parse_kv(&ev.detail, "round")
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(ev.round);
                let w_val = parse_kv(&ev.detail, "W")
                    .and_then(parse_u32_hex)
                    .unwrap_or(0);
                let words = parse_kv(&ev.detail, "state").and_then(parse_state_words);

                if r == 0 {
                    if blk == 0 {
                        if sha_active {
                            flush_sha_block(
                                &mut sha_state,
                                &mut sha_last_round_words,
                                &mut out,
                                &mut step,
                                true,
                            );
                        }
                        sha_state = SHA256_IV;
                    } else if sha_prev_block.is_some_and(|pb| pb != blk) {
                        flush_sha_block(
                            &mut sha_state,
                            &mut sha_last_round_words,
                            &mut out,
                            &mut step,
                            false,
                        );
                    }
                    sha_prev_block = Some(blk);
                    sha_w_preview.clear();
                    sha_active = true;
                }

                if matches!(r, 0 | 1 | 15 | 16 | 63) {
                    sha_w_preview.push(format!("W[{r}]={w_val:08x}"));
                }

                if r == 0 {
                    step += 1;
                    out.push(TraceEvent {
                        step,
                        round: blk,
                        party: Some("SHA256".to_string()),
                        kind: "sha256.schedule".to_string(),
                        detail: format!("W[0..64] block {blk} schedule started (W[0]={w_val:08x})"),
                    });
                }

                if let Some([a, b, c, d, e, f, g, hh]) = words {
                    sha_last_round_words = Some([a, b, c, d, e, f, g, hh]);
                    step += 1;
                    out.push(TraceEvent {
                        step,
                        round: r,
                        party: Some("SHA256".to_string()),
                        kind: "sha256.round".to_string(),
                        detail: format!(
                            "round {r:02} W[{r}]={w_val:08x} (a..h)=({a:08x},{b:08x},{c:08x},{d:08x},{e:08x},{f:08x},{g:08x},{hh:08x})"
                        ),
                    });
                }
            }
            "primitive.aes128.round" => {
                if sha_active {
                    flush_sha_block(
                        &mut sha_state,
                        &mut sha_last_round_words,
                        &mut out,
                        &mut step,
                        true,
                    );
                    sha_active = false;
                }
                let r = parse_kv(&ev.detail, "round")
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(ev.round);
                if r == 0 {
                    let ark = parse_kv(&ev.detail, "after_add_round_key").unwrap_or("");
                    step += 1;
                    out.push(TraceEvent {
                        step,
                        round: 0,
                        party: Some("AES128".to_string()),
                        kind: "aes128.round".to_string(),
                        detail: format!("round 00 AddRoundKey={ark}"),
                    });
                } else {
                    let sub = parse_kv(&ev.detail, "sub").unwrap_or("");
                    let shift = parse_kv(&ev.detail, "shift").unwrap_or("");
                    let mix = parse_kv(&ev.detail, "mix").unwrap_or("");
                    let ark = parse_kv(&ev.detail, "ark").unwrap_or("");
                    step += 1;
                    let detail = if r < 10 {
                        format!(
                            "round {r:02} SubBytes={sub} ShiftRows={shift} MixColumns={mix} AddRoundKey={ark}"
                        )
                    } else {
                        format!(
                            "round {r:02} SubBytes={sub} ShiftRows={shift} AddRoundKey={ark}"
                        )
                    };
                    out.push(TraceEvent {
                        step,
                        round: r,
                        party: Some("AES128".to_string()),
                        kind: "aes128.round".to_string(),
                        detail,
                    });
                    if r == 10 && !ark.is_empty() {
                        step += 1;
                        out.push(TraceEvent {
                            step,
                            round: 10,
                            party: Some("AES128".to_string()),
                            kind: "aes128.ciphertext".to_string(),
                            detail: format!("ciphertext=0x{ark}"),
                        });
                    }
                }
            }
            _ => {}
        }
    }

    if sha_active {
        flush_sha_block(
            &mut sha_state,
            &mut sha_last_round_words,
            &mut out,
            &mut step,
            true,
        );
    }

    out
}
