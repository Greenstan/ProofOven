use aes::cipher::{generic_array::GenericArray, BlockDecrypt, BlockEncrypt, KeyInit};
use aes::Aes128;

// ============================================================================
// Legacy AES Modes: AES_ECB & AES_CBC_NoMAC (PKCS#7 padded, unauthenticated)
// ============================================================================

pub(super) fn aes128_ecb_apply(data: &[u8], key: &[u8], decrypt: bool) -> Result<Vec<u8>, String> {
    let key_arr: [u8; 16] = key
        .try_into()
        .map_err(|_| format!("AES_ECB requires a 16-byte key, got {} bytes", key.len()))?;
    if data.len() % 16 != 0 {
        return Err(format!(
            "AES_ECB requires input length to be a multiple of 16 bytes, got {} bytes",
            data.len()
        ));
    }
    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks_exact(16) {
        let mut blk = *GenericArray::from_slice(chunk);
        if decrypt {
            cipher.decrypt_block(&mut blk);
        } else {
            cipher.encrypt_block(&mut blk);
        }
        out.extend_from_slice(&blk);
    }
    Ok(out)
}

pub(super) fn aes128_cbc_nomac_encrypt(pt: &[u8], key: &[u8], iv: &[u8]) -> Result<Vec<u8>, String> {
    let key_arr: [u8; 16] = key.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte key, got {} bytes",
            key.len()
        )
    })?;
    let iv_arr: [u8; 16] = iv.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte IV, got {} bytes",
            iv.len()
        )
    })?;
    let pad = 16 - (pt.len() % 16);
    let mut padded = Vec::with_capacity(pt.len() + pad);
    padded.extend_from_slice(pt);
    padded.extend(std::iter::repeat_n(pad as u8, pad));

    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut prev = iv_arr;
    let mut out = Vec::with_capacity(padded.len());
    for chunk in padded.chunks_exact(16) {
        let mut xored = [0u8; 16];
        for i in 0..16 {
            xored[i] = chunk[i] ^ prev[i];
        }
        let mut blk = *GenericArray::from_slice(&xored);
        cipher.encrypt_block(&mut blk);
        prev.copy_from_slice(&blk);
        out.extend_from_slice(&blk);
    }
    Ok(out)
}

pub(super) fn aes128_cbc_nomac_decrypt(ct: &[u8], key: &[u8], iv: &[u8]) -> Result<Vec<u8>, String> {
    let key_arr: [u8; 16] = key.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte key, got {} bytes",
            key.len()
        )
    })?;
    let iv_arr: [u8; 16] = iv.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte IV, got {} bytes",
            iv.len()
        )
    })?;
    if ct.is_empty() || ct.len() % 16 != 0 {
        return Err(format!(
            "AES_CBC_NoMAC.decrypt requires non-empty ciphertext with length a multiple of 16, got {} bytes",
            ct.len()
        ));
    }
    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut prev = iv_arr;
    let mut padded = Vec::with_capacity(ct.len());
    for chunk in ct.chunks_exact(16) {
        let mut blk = *GenericArray::from_slice(chunk);
        cipher.decrypt_block(&mut blk);
        for i in 0..16 {
            padded.push(blk[i] ^ prev[i]);
        }
        prev.copy_from_slice(chunk);
    }
    let Some(&last_byte) = padded.last() else {
        return Err("AES_CBC_NoMAC.decrypt: empty plaintext".to_string());
    };
    let pad = last_byte as usize;
    if pad == 0 || pad > 16 || pad > padded.len() {
        return Err("AES_CBC_NoMAC.decrypt: invalid PKCS#7 padding".to_string());
    }
    if !padded[padded.len() - pad..].iter().all(|&b| b as usize == pad) {
        return Err("AES_CBC_NoMAC.decrypt: invalid PKCS#7 padding".to_string());
    }
    padded.truncate(padded.len() - pad);
    Ok(padded)
}

pub(super) fn cbc_mac_aes128(key: &[u8], msg: &[u8]) -> Result<[u8; 16], String> {
    let key_arr: [u8; 16] = key
        .try_into()
        .map_err(|_| "CBC_MAC.mac requires a 16-byte AES-128 key".to_string())?;
    if msg.is_empty() || msg.len() % 16 != 0 {
        return Err(format!(
            "CBC_MAC.mac requires non-empty message with length a multiple of 16 bytes, got {} bytes",
            msg.len()
        ));
    }
    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut state = [0u8; 16];
    for chunk in msg.chunks_exact(16) {
        let mut blk = GenericArray::from([0u8; 16]);
        for i in 0..16 {
            blk[i] = state[i] ^ chunk[i];
        }
        cipher.encrypt_block(&mut blk);
        state.copy_from_slice(&blk);
    }
    Ok(state)
}
