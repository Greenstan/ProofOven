use crate::stdlib::{make_builtin_fn, make_namespace};
use crate::value::Value;

// ============================================================================
// Namespaces: `std.classical` & `std.legacy`
// ============================================================================

pub fn classical_namespace() -> Value {
    make_namespace(
        "std.classical",
        vec![
            (
                "Caesar",
                make_namespace(
                    "std.classical.Caesar",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Caesar.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Caesar.decrypt")),
                    ],
                ),
            ),
            (
                "Vigenere",
                make_namespace(
                    "std.classical.Vigenere",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Vigenere.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Vigenere.decrypt")),
                    ],
                ),
            ),
            (
                "Affine",
                make_namespace(
                    "std.classical.Affine",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Affine.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Affine.decrypt")),
                    ],
                ),
            ),
            (
                "Substitution",
                make_namespace(
                    "std.classical.Substitution",
                    vec![
                        (
                            "encrypt",
                            make_builtin_fn("std.classical.Substitution.encrypt"),
                        ),
                        (
                            "decrypt",
                            make_builtin_fn("std.classical.Substitution.decrypt"),
                        ),
                    ],
                ),
            ),
            (
                "Hill",
                make_namespace(
                    "std.classical.Hill",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Hill.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Hill.decrypt")),
                    ],
                ),
            ),
            (
                "OTP",
                make_namespace(
                    "std.classical.OTP",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.OTP.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.OTP.decrypt")),
                    ],
                ),
            ),
            (
                "RailFence",
                make_namespace(
                    "std.classical.RailFence",
                    vec![
                        (
                            "encrypt",
                            make_builtin_fn("std.classical.RailFence.encrypt"),
                        ),
                        (
                            "decrypt",
                            make_builtin_fn("std.classical.RailFence.decrypt"),
                        ),
                    ],
                ),
            ),
        ],
    )
}

pub fn legacy_namespace() -> Value {
    make_namespace(
        "std.legacy",
        vec![
            (
                "DES",
                make_namespace(
                    "std.legacy.DES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.DES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.DES.decrypt")),
                    ],
                ),
            ),
            (
                "TripleDES",
                make_namespace(
                    "std.legacy.TripleDES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.TripleDES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.TripleDES.decrypt")),
                    ],
                ),
            ),
            (
                "DoubleDES",
                make_namespace(
                    "std.legacy.DoubleDES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.DoubleDES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.DoubleDES.decrypt")),
                    ],
                ),
            ),
            (
                "RC4",
                make_namespace(
                    "std.legacy.RC4",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.RC4.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.RC4.decrypt")),
                    ],
                ),
            ),
            ("MD5", make_builtin_fn("std.legacy.MD5")),
            ("SHA1", make_builtin_fn("std.legacy.SHA1")),
            ("CRC32", make_builtin_fn("std.legacy.CRC32")),
            (
                "AES_ECB",
                make_namespace(
                    "std.legacy.AES_ECB",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.AES_ECB.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.AES_ECB.decrypt")),
                    ],
                ),
            ),
            (
                "AES_CBC_NoMAC",
                make_namespace(
                    "std.legacy.AES_CBC_NoMAC",
                    vec![
                        (
                            "encrypt",
                            make_builtin_fn("std.legacy.AES_CBC_NoMAC.encrypt"),
                        ),
                        (
                            "decrypt",
                            make_builtin_fn("std.legacy.AES_CBC_NoMAC.decrypt"),
                        ),
                    ],
                ),
            ),
            (
                "TextbookRSA",
                make_namespace(
                    "std.legacy.TextbookRSA",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.TextbookRSA.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.TextbookRSA.decrypt")),
                    ],
                ),
            ),
            (
                "CBC_MAC",
                make_namespace(
                    "std.legacy.CBC_MAC",
                    vec![("mac", make_builtin_fn("std.legacy.CBC_MAC.mac"))],
                ),
            ),
        ],
    )
}
