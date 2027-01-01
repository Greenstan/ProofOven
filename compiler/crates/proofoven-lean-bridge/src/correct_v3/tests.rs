//! Unit tests for `correct_v3` trace injection rejection.

#![cfg(test)]

use super::extract::{find_fn_decl_full, find_scheme_body};
use super::verify::{
    certify_correct_v3_with_lean, synthesize_correct_v3_for_scheme_with_trace_override,
};
use proofoven_ir::invert::{context_from_source_file, derive_inverse_with_trace};

    #[test]
    fn injected_trace_omitting_and_wrong_encrypt_bodies_rejected() {
        let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../tests/phase11_wave7/derived/derived_caesar.oven");
        let src = std::fs::read_to_string(&path).expect("read derived caesar fixture");
        let ast = proofoven_syntax::parse(&src).expect("parse fixture");
        let ir = proofoven_ir::lower_and_check(ast).ir;
        let scheme = ir
            .schemes
            .iter()
            .find(|s| s.name == "DerivedCaesar")
            .expect("DerivedCaesar scheme");
        let mut path_items = Vec::new();
        let scheme_body = find_scheme_body(&ir.ast.items, &mut path_items, &scheme.qualified_name)
            .expect("scheme body");
        let enc_fn = find_fn_decl_full(scheme_body, "encrypt").expect("encrypt FnDecl");
        let ctx = context_from_source_file(&ir.ast);
        let derived = derive_inverse_with_trace(&enc_fn, "pt", &ctx).expect("derive trace");
        assert!(!derived.steps.is_empty());

        let honest = synthesize_correct_v3_for_scheme_with_trace_override(&ir, scheme, None)
            .expect("honest lowering");
        assert!(honest.rust_accepted, "{:?}", honest.failure_reason);

        // Inject a trace that omits a real encrypt step while keeping the real
        // Lowerer-produced encrypt/decrypt bodies in the certificate.
        let mut truncated = derived.steps.clone();
        truncated.pop();
        let outcome = synthesize_correct_v3_for_scheme_with_trace_override(
            &ir,
            scheme,
            Some(&truncated),
        )
        .expect("lowering with injected trace");
        assert!(
            !outcome.rust_accepted,
            "trace omitting a real encrypt step must be rejected against real bodies"
        );
        assert!(outcome.failure_reason.is_some());
        let lean_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../lean");
        let cert = outcome.certificate.as_ref().expect("injected-trace cert");
        let lean = certify_correct_v3_with_lean(cert, Some(&lean_root));
        assert!(
            !lean.accepted,
            "live Lean accepted a certificate built from a trace omitting a real step\nsource:\n{}",
            lean.lean_source
        );
    }
