/// Static member tables generated from the `scheme` declarations embedded in the
/// stdlib `.oven` modules (Spec 13 Step 8 / Spec 14 STD-27, STD-28).
/// Each entry maps a namespace member to its canonical Layer-1 dispatch name.
pub(super) fn scheme_member_targets(
    scheme_name: &str,
    canonical_prefix: &str,
) -> &'static [(&'static str, &'static str)] {
    match (scheme_name, canonical_prefix) {
        ("ABE", "ABE") => &[
            ("setup", "ABE.setup"),
            ("keygen", "ABE.keygen"),
            ("encrypt", "ABE.encrypt"),
            ("decrypt", "ABE.decrypt"),
        ],
        ("AES_CBC_NoMAC", "std.legacy.AES_CBC_NoMAC") => &[
            ("encrypt", "std.legacy.AES_CBC_NoMAC.encrypt"),
            ("decrypt", "std.legacy.AES_CBC_NoMAC.decrypt"),
        ],
        ("AES_CFB", "AES_CFB") => &[
            ("encrypt", "AES_CFB.encrypt"),
            ("decrypt", "AES_CFB.decrypt"),
        ],
        ("AES_CMAC", "AES_CMAC") => &[("mac", "AES_CMAC.mac"), ("verify", "AES_CMAC.verify")],
        ("AES_CTR", "AES_CTR") => &[
            ("encrypt", "AES_CTR.encrypt"),
            ("decrypt", "AES_CTR.decrypt"),
        ],
        ("AES_ECB", "std.legacy.AES_ECB") => &[
            ("encrypt", "std.legacy.AES_ECB.encrypt"),
            ("decrypt", "std.legacy.AES_ECB.decrypt"),
        ],
        ("AES_OFB", "AES_OFB") => &[
            ("encrypt", "AES_OFB.encrypt"),
            ("decrypt", "AES_OFB.decrypt"),
        ],
        ("AdaptorSig", "AdaptorSig") => &[
            ("keygen", "AdaptorSig.keygen"),
            ("gen_statement", "AdaptorSig.keygen"),
            ("pre_sign", "AdaptorSig.pre_sign"),
            ("pre_verify", "AdaptorSig.pre_verify"),
            ("adapt", "AdaptorSig.adapt"),
            ("verify", "AdaptorSig.verify"),
            ("extract", "AdaptorSig.extract"),
        ],
        ("Affine", "std.classical.Affine") => &[
            ("encrypt", "std.classical.Affine.encrypt"),
            ("decrypt", "std.classical.Affine.decrypt"),
        ],
        ("BroadcastEnc", "BroadcastEnc") => &[
            ("setup", "BroadcastEnc.setup"),
            ("keygen", "BroadcastEnc.keygen"),
            ("encrypt", "BroadcastEnc.encrypt"),
            ("decrypt", "BroadcastEnc.decrypt"),
        ],
        ("CBC_MAC", "std.legacy.CBC_MAC") => &[("mac", "std.legacy.CBC_MAC.mac")],
        ("Caesar", "std.classical.Caesar") => &[
            ("encrypt", "std.classical.Caesar.encrypt"),
            ("decrypt", "std.classical.Caesar.decrypt"),
        ],
        ("DoubleDES", "std.legacy.DoubleDES") => &[
            ("encrypt", "std.legacy.DoubleDES.encrypt"),
            ("decrypt", "std.legacy.DoubleDES.decrypt"),
        ],
        ("ElGamal", "ElGamal") => &[
            ("keygen", "ElGamal.keygen"),
            ("encrypt", "ElGamal.encrypt"),
            ("decrypt", "ElGamal.decrypt"),
        ],
        ("FROST", "FROST") => &[
            ("keygen", "FROST.keygen"),
            ("nonce_commit", "FROST.nonce_commit"),
            ("sign_share", "FROST.sign_share"),
            ("aggregate", "FROST.aggregate"),
            ("verify", "FROST.verify"),
        ],
        ("GoldwasserMicali", "GoldwasserMicali") => &[
            ("keygen", "GoldwasserMicali.keygen"),
            ("encrypt", "GoldwasserMicali.encrypt"),
            ("decrypt", "GoldwasserMicali.decrypt"),
        ],
        ("HMAC_SHA256", "HMAC_SHA256") => &[("mac", "HMAC_SHA256.mac")],
        ("Hill", "std.classical.Hill") => &[
            ("encrypt", "std.classical.Hill.encrypt"),
            ("decrypt", "std.classical.Hill.decrypt"),
        ],
        ("IPFE", "IPFE") => &[
            ("setup", "IPFE.setup"),
            ("keygen", "IPFE.keygen"),
            ("encrypt", "IPFE.encrypt"),
            ("decrypt", "IPFE.decrypt"),
        ],
        ("LatticeTLP", "LatticeTLP") => &[
            ("setup", "LatticeTLP.setup"),
            ("lock", "LatticeTLP.lock"),
            ("unlock", "LatticeTLP.unlock"),
            ("trapdoor_unlock", "LatticeTLP.trapdoor_unlock"),
        ],
        ("OTP", "std.classical.OTP") => &[
            ("keygen", "std.classical.OTP.keygen"),
            ("encrypt", "std.classical.OTP.encrypt"),
            ("decrypt", "std.classical.OTP.decrypt"),
        ],
        ("Paillier", "Paillier") => &[
            ("keygen", "Paillier.keygen"),
            ("encrypt", "Paillier.encrypt"),
            ("decrypt", "Paillier.decrypt"),
        ],
        ("PathORAM", "PathORAM") => &[("init", "PathORAM.init"), ("access", "PathORAM.access")],
        ("PuncturedPRF", "PuncturedPRF") => &[
            ("keygen", "PuncturedPRF.keygen"),
            ("eval", "PuncturedPRF.eval"),
            ("puncture", "PuncturedPRF.puncture"),
            ("eval_punctured", "PuncturedPRF.eval_punctured"),
        ],
        ("RSA_OAEP", "RSA_OAEP") => &[
            ("keygen", "RSA_OAEP.keygen"),
            ("encrypt", "RSA_OAEP.encrypt"),
            ("decrypt", "RSA_OAEP.decrypt"),
        ],
        ("RSA_PSS", "RSA_PSS") => &[
            ("keygen", "RSA_PSS.keygen"),
            ("sign", "RSA_PSS.sign"),
            ("verify", "RSA_PSS.verify"),
        ],
        ("Rabin", "Rabin") => &[
            ("keygen", "Rabin.keygen"),
            ("eval", "Rabin.eval"),
            ("invert", "Rabin.invert"),
        ],
        ("RailFence", "std.classical.RailFence") => &[
            ("encrypt", "std.classical.RailFence.encrypt"),
            ("decrypt", "std.classical.RailFence.decrypt"),
        ],
        ("Shamir", "Shamir") => &[
            ("split", "Shamir.split"),
            ("reconstruct", "Shamir.reconstruct"),
        ],
        ("SigmaBullets", "SigmaBullets") => &[
            ("prove", "SigmaBullets.prove"),
            ("verify", "SigmaBullets.verify"),
            ("pedersen_commit", "SigmaBullets.pedersen_commit"),
            ("prove_ipa", "SigmaBullets.prove_ipa"),
            ("verify_ipa", "SigmaBullets.verify_ipa"),
        ],
        ("Substitution", "std.classical.Substitution") => &[
            ("encrypt", "std.classical.Substitution.encrypt"),
            ("decrypt", "std.classical.Substitution.decrypt"),
        ],
        ("TLP", "TLP") => &[
            ("setup", "TLP.setup"),
            ("lock", "TLP.lock"),
            ("unlock", "TLP.unlock"),
            ("trapdoor_unlock", "TLP.trapdoor_unlock"),
        ],
        ("TextbookRSA", "std.legacy.TextbookRSA") => &[
            ("encrypt", "std.legacy.TextbookRSA.encrypt"),
            ("decrypt", "std.legacy.TextbookRSA.decrypt"),
        ],
        ("TraitorTracing", "TraitorTracing") => &[
            ("setup", "TraitorTracing.setup"),
            ("keygen", "TraitorTracing.keygen"),
            ("encrypt", "TraitorTracing.encrypt"),
            ("encrypt_index", "TraitorTracing.encrypt_index"),
            ("decrypt", "TraitorTracing.decrypt"),
            ("trace_keys", "TraitorTracing.trace_keys"),
        ],
        ("TripleDES", "std.legacy.TripleDES") => &[
            ("encrypt", "std.legacy.TripleDES.encrypt"),
            ("decrypt", "std.legacy.TripleDES.decrypt"),
        ],
        ("VDF", "VDF") => &[
            ("eval", "VDF.eval"),
            ("verify", "VDF.verify"),
            ("challenge_prime", "VDF.challenge_prime"),
        ],
        ("Vigenere", "std.classical.Vigenere") => &[
            ("encrypt", "std.classical.Vigenere.encrypt"),
            ("decrypt", "std.classical.Vigenere.decrypt"),
        ],
        ("ZKP", "ZKP") => &[
            ("prove", "SigmaBullets.prove"),
            ("verify", "ZKP.verify"),
            ("pedersen_commit", "SigmaBullets.pedersen_commit"),
            ("prove_ipa", "SigmaBullets.prove_ipa"),
            ("verify_ipa", "SigmaBullets.verify_ipa"),
        ],
        ("iO", "iO") => &[
            ("obfuscate", "iO.obfuscate"),
            ("eval", "iO.eval"),
            ("check_equiv", "iO.check_equiv"),
            ("sw_pke_keygen", "iO.sw_pke_keygen"),
            ("sw_pke_encrypt", "iO.sw_pke_encrypt"),
            ("sw_pke_decrypt", "iO.sw_pke_decrypt"),
        ],
        _ => &[],
    }
}
