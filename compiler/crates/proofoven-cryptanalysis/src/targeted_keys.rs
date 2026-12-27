//! Pure-Rust RSA key-file decoding for Mode B targets.
//!
//! Supported inputs:
//! - PEM `RSA PUBLIC KEY` (PKCS#1 RSAPublicKey)
//! - PEM `PUBLIC KEY` (SubjectPublicKeyInfo with rsaEncryption)
//! - PEM `RSA PRIVATE KEY` (PKCS#1 RSAPrivateKey)
//! - PEM `PRIVATE KEY` (PKCS#8 PrivateKeyInfo wrapping RSA)
//! - raw DER of any of the above
//! - OpenSSH `ssh-rsa` public key lines
//!
//! Encrypted private keys and non-RSA keys return an explicit error rather
//! than being guessed.

use crate::targeted::{apply_target_params, ConcreteTarget, RsaKeyTarget};
use crate::targeted_oven::TargetDocument;
use num_bigint::BigInt;
use num_traits::Zero;
use std::fs;
use std::path::Path;

const OID_RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];

fn b64_val(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'Z' => Some(c - b'A'),
        b'a'..=b'z' => Some(c - b'a' + 26),
        b'0'..=b'9' => Some(c - b'0' + 52),
        b'+' | b'-' => Some(62),
        b'/' | b'_' => Some(63),
        _ => None,
    }
}

fn base64_decode(raw: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(raw.len() * 3 / 4);
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    for b in raw.bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if b == b'=' {
            break;
        }
        let v = b64_val(b).ok_or_else(|| format!("invalid base64 byte 0x{b:02x}"))?;
        acc = (acc << 6) | v as u32;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((acc >> bits) as u8);
        }
    }
    Ok(out)
}

struct Der<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Der<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn read_tlv(&mut self) -> Result<(u8, &'a [u8]), String> {
        if self.pos >= self.data.len() {
            return Err("truncated DER element".to_string());
        }
        let tag = self.data[self.pos];
        self.pos += 1;
        if self.pos >= self.data.len() {
            return Err("truncated DER length".to_string());
        }
        let first = self.data[self.pos];
        self.pos += 1;
        let len = if first & 0x80 == 0 {
            first as usize
        } else {
            let n = (first & 0x7f) as usize;
            if n == 0 || n > 4 || self.pos + n > self.data.len() {
                return Err("invalid DER length".to_string());
            }
            let mut v = 0usize;
            for _ in 0..n {
                v = (v << 8) | self.data[self.pos] as usize;
                self.pos += 1;
            }
            v
        };
        if self.pos + len > self.data.len() {
            return Err("DER element extends past end of input".to_string());
        }
        let content = &self.data[self.pos..self.pos + len];
        self.pos += len;
        Ok((tag, content))
    }

    fn read_integer(&mut self) -> Result<BigInt, String> {
        let (tag, content) = self.read_tlv()?;
        if tag != 0x02 {
            return Err(format!("expected DER INTEGER (0x02), got 0x{tag:02x}"));
        }
        if content.is_empty() {
            return Err("empty DER INTEGER".to_string());
        }
        // Integer is non-negative in RSA key structures.
        if content[0] & 0x80 != 0 {
            return Err("negative DER INTEGER where non-negative expected".to_string());
        }
        let body = if content.len() > 1 && content[0] == 0 {
            &content[1..]
        } else {
            content
        };
        Ok(BigInt::from_bytes_be(num_bigint::Sign::Plus, body))
    }

    fn read_sequence(&mut self) -> Result<Der<'a>, String> {
        let (tag, content) = self.read_tlv()?;
        if tag != 0x30 {
            return Err(format!("expected DER SEQUENCE (0x30), got 0x{tag:02x}"));
        }
        Ok(Der::new(content))
    }
}

fn parse_rsa_public_key_der(der: &[u8]) -> Result<RsaKeyTarget, String> {
    let mut seq = Der::new(der).read_sequence()?;
    let n = seq.read_integer()?;
    let e = seq.read_integer()?;
    if n <= BigInt::from(1) || e <= BigInt::from(1) {
        return Err("invalid RSA public key (n or e <= 1)".to_string());
    }
    Ok(RsaKeyTarget::public(n, e))
}

fn parse_rsa_private_key_der(der: &[u8]) -> Result<RsaKeyTarget, String> {
    let mut seq = Der::new(der).read_sequence()?;
    let version = seq.read_integer()?;
    if version != BigInt::zero() && version != BigInt::from(1) {
        return Err(format!("unsupported RSA private key version {version}"));
    }
    let n = seq.read_integer()?;
    let e = seq.read_integer()?;
    let d = seq.read_integer()?;
    let p = seq.read_integer()?;
    let q = seq.read_integer()?;
    let dp = seq.read_integer()?;
    let dq = seq.read_integer()?;
    let qinv = seq.read_integer()?;
    let mut key = RsaKeyTarget::public(n, e);
    key.d = Some(d);
    key.p = Some(p);
    key.q = Some(q);
    key.dp = Some(dp);
    key.dq = Some(dq);
    key.qinv = Some(qinv);
    Ok(key)
}

fn oid_matches(algorithm_der: &[u8], oid: &[u8]) -> bool {
    let mut d = Der::new(algorithm_der);
    let Ok((0x06, oid_bytes)) = d.read_tlv() else {
        return false;
    };
    oid_bytes == oid
}

fn parse_public_key_info_der(der: &[u8]) -> Result<RsaKeyTarget, String> {
    let mut seq = Der::new(der).read_sequence()?;
    let (tag, alg) = seq
        .read_tlv()
        .map_err(|e| format!("algorithm identifier: {e}"))?;
    if tag != 0x30 {
        return Err("SPKI algorithm field is not a SEQUENCE".to_string());
    }
    if !oid_matches(alg, OID_RSA_ENCRYPTION) {
        return Err("SPKI key is not rsaEncryption (only RSA keys are supported)".to_string());
    }
    let (tag, bitstring) = seq
        .read_tlv()
        .map_err(|e| format!("subjectPublicKey: {e}"))?;
    if tag != 0x03 || bitstring.is_empty() {
        return Err("expected non-empty BIT STRING for subjectPublicKey".to_string());
    }
    if bitstring[0] != 0 {
        return Err("BIT STRING has non-zero unused-bit count".to_string());
    }
    parse_rsa_public_key_der(&bitstring[1..])
}

fn parse_pkcs8_private_key_der(der: &[u8]) -> Result<RsaKeyTarget, String> {
    let mut seq = Der::new(der).read_sequence()?;
    let _version = seq.read_integer()?;
    let (tag, alg) = seq
        .read_tlv()
        .map_err(|e| format!("algorithm identifier: {e}"))?;
    if tag != 0x30 || !oid_matches(alg, OID_RSA_ENCRYPTION) {
        return Err(
            "PKCS#8 private key is not rsaEncryption (only unencrypted RSA keys are supported)"
                .to_string(),
        );
    }
    let (tag, inner) = seq
        .read_tlv()
        .map_err(|e| format!("privateKey OCTET STRING: {e}"))?;
    if tag != 0x04 {
        return Err("expected OCTET STRING for PKCS#8 privateKey".to_string());
    }
    parse_rsa_private_key_der(inner)
}

fn parse_der_any(der: &[u8], pem_label: Option<&str>) -> Result<RsaKeyTarget, String> {
    if let Some(label) = pem_label {
        if label.contains("ENCRYPTED") {
            return Err(
                "encrypted PEM keys are not supported; decrypt the key before passing it".to_string(),
            );
        }
        match label {
            "RSA PUBLIC KEY" => return parse_rsa_public_key_der(der),
            "PUBLIC KEY" => return parse_public_key_info_der(der),
            "RSA PRIVATE KEY" => return parse_rsa_private_key_der(der),
            "PRIVATE KEY" => return parse_pkcs8_private_key_der(der),
            "CERTIFICATE" | "X509 CERTIFICATE" => {
                return Err(
                    "X.509 certificate decoding is not supported; extract the SPKI PUBLIC KEY block"
                        .to_string(),
                );
            }
            other => {
                return Err(format!(
                    "unsupported PEM block `{other}` (expected RSA PUBLIC KEY, PUBLIC KEY, RSA PRIVATE KEY, or PRIVATE KEY)"
                ));
            }
        }
    }
    // Raw DER: try private-key structures first because they carry more fields.
    parse_rsa_private_key_der(der)
        .or_else(|_| parse_pkcs8_private_key_der(der))
        .or_else(|_| parse_public_key_info_der(der))
        .or_else(|_| parse_rsa_public_key_der(der))
        .map_err(|_| "could not decode DER as an RSA public/private key".to_string())
}

fn parse_pem_rsa(raw: &str) -> Result<RsaKeyTarget, String> {
    let mut label: Option<String> = None;
    let mut body = String::new();
    for line in raw.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("-----BEGIN ") {
            let Some(l) = rest.strip_suffix("-----") else {
                return Err("malformed PEM BEGIN line".to_string());
            };
            label = Some(l.to_string());
            body.clear();
        } else if t.starts_with("-----END ") {
            let Some(l) = label.take() else {
                return Err("PEM END without BEGIN".to_string());
            };
            let der = base64_decode(&body)?;
            return parse_der_any(&der, Some(&l));
        } else if label.is_some() {
            body.push_str(t);
        }
    }
    Err("PEM block has no END line".to_string())
}

fn parse_openssh_rsa(raw: &str) -> Result<RsaKeyTarget, String> {
    let mut parts = raw.split_whitespace();
    let key_type = parts.next().unwrap_or("");
    if key_type != "ssh-rsa" {
        return Err(format!(
            "unsupported OpenSSH key type `{key_type}` (only ssh-rsa is supported)"
        ));
    }
    let blob_b64 = parts.next().ok_or_else(|| "missing OpenSSH key blob".to_string())?;
    let blob = base64_decode(blob_b64)?;
    let mut d = Der::new(&blob);
    let (len1, t) = read_ssh_string(&mut d)?;
    let _ = len1;
    if t != b"ssh-rsa" {
        return Err("OpenSSH blob key type is not ssh-rsa".to_string());
    }
    let (_le, e_bytes) = read_ssh_string(&mut d)?;
    let (_ln, n_bytes) = read_ssh_string(&mut d)?;
    let e = BigInt::from_bytes_be(num_bigint::Sign::Plus, trim_mpint(&e_bytes));
    let n = BigInt::from_bytes_be(num_bigint::Sign::Plus, trim_mpint(&n_bytes));
    if n <= BigInt::from(1) || e <= BigInt::from(1) {
        return Err("invalid ssh-rsa key (n or e <= 1)".to_string());
    }
    Ok(RsaKeyTarget::public(n, e))
}

fn read_ssh_string<'a>(d: &mut Der<'a>) -> Result<(usize, &'a [u8]), String> {
    if d.pos + 4 > d.data.len() {
        return Err("truncated OpenSSH string length".to_string());
    }
    let len = u32::from_be_bytes([
        d.data[d.pos],
        d.data[d.pos + 1],
        d.data[d.pos + 2],
        d.data[d.pos + 3],
    ]) as usize;
    d.pos += 4;
    if d.pos + len > d.data.len() {
        return Err("truncated OpenSSH string".to_string());
    }
    let out = &d.data[d.pos..d.pos + len];
    d.pos += len;
    Ok((len, out))
}

fn trim_mpint(bytes: &[u8]) -> &[u8] {
    if bytes.len() > 1 && bytes[0] == 0 {
        &bytes[1..]
    } else {
        bytes
    }
}

/// Decode an RSA key from PEM, raw DER, or OpenSSH public-key text.
pub fn parse_rsa_key_text(raw: &str) -> Result<RsaKeyTarget, String> {
    let trimmed = raw.trim();
    if trimmed.starts_with("-----BEGIN ") {
        return parse_pem_rsa(trimmed);
    }
    if trimmed.starts_with("ssh-rsa ") || trimmed.starts_with("ssh-ed25519 ") || trimmed.starts_with("ecdsa-") {
        return parse_openssh_rsa(trimmed);
    }
    // Try OpenSSH if it looks like `<type> <base64>`.
    let mut it = trimmed.split_whitespace();
    if let (Some(first), Some(_second)) = (it.next(), it.next())
        && first.contains('-')
    {
        return parse_openssh_rsa(trimmed);
    }
    Err("unrecognized key text (expected PEM or OpenSSH ssh-rsa)".to_string())
}

/// Load a key file (PEM/DER/OpenSSH text) into a single-target document,
/// applying optional Mode-B parameter overrides.
pub fn load_rsa_key_file(
    path: &Path,
    params: &std::collections::BTreeMap<String, String>,
) -> Result<TargetDocument, String> {
    let bytes = fs::read(path)
        .map_err(|e| format!("failed to read key file `{}`: {e}", path.display()))?;
    let mut key = if let Ok(text) = std::str::from_utf8(&bytes) {
        parse_rsa_key_text(text).or_else(|text_err| {
            parse_der_any(&bytes, None).map_err(|der_err| {
                format!("{text_err}; raw DER decode also failed: {der_err}")
            })
        })?
    } else {
        parse_der_any(&bytes, None)?
    };
    key.label = Some(
        path.file_name()
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_else(|| path.display().to_string()),
    );
    let mut target = ConcreteTarget::RsaKey(key);
    if !params.is_empty() {
        apply_target_params(&mut target, params)?;
    }
    Ok(TargetDocument {
        targets: vec![target],
        candidates: None,
    })
}
