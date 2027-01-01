#![cfg(test)]

use std::collections::BTreeMap;

use super::nonce_slots::resolve_reusable_key_slot;

mod scheme_role_tests {
    use super::*;

    #[test]
    fn unannotated_foo_gcm_custom_has_no_reusable_key_slot() {
        let schemes = BTreeMap::new();
        let key_param_slots = BTreeMap::new();
        assert_eq!(
            resolve_reusable_key_slot("FooGCM_Custom.encrypt", 3, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("hmac_evil", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("hkdf_evil", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("OTP.encrypt", 2, &schemes, &key_param_slots),
            (true, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("AES_GCM.encrypt", 3, &schemes, &key_param_slots),
            (false, Some(0))
        );
        assert_eq!(
            resolve_reusable_key_slot("AES_GCM.encrypt", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("HMAC", 2, &schemes, &key_param_slots),
            (false, Some(0))
        );
    }
}
