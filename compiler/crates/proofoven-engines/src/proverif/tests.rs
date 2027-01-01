#![cfg(test)]

use super::terms::{collect_step_consts, collect_term_consts};
use super::validate_proverif_model;
use crate::ir_model::{RoleStep, SymTerm};
use std::collections::BTreeSet;

#[test]
fn guard_p4_rejects_unverified_axiom() {
    let bad = "free c: channel.\naxiom x: bitstring; event(Foo(x)).\nprocess 0\n";
    assert!(validate_proverif_model(bad).is_err());

    let commented = "(* axiom x: bitstring; event(Foo(x)). *)\nfree c: channel.\nprocess 0\n";
    assert!(validate_proverif_model(commented).is_ok());
}

#[test]
fn rt_w5_06_token_axiom_scanner_catches_midline_newline_comment_and_nesting() {
    assert!(validate_proverif_model("free c: channel. axiom x: bitstring; event(F(x)).\n").is_err());
    assert!(validate_proverif_model("axiom\nx: bitstring; event(F(x)).\n").is_err());
    assert!(validate_proverif_model("axiom(*c*)x: bitstring; event(F(x)).\n").is_err());
    assert!(validate_proverif_model("(* outer (* inner *) *) axiom x: bitstring.\n").is_err());
    assert!(validate_proverif_model("let s = \"(*\" in axiom x: bitstring.\n").is_err());
    assert!(validate_proverif_model("(* outer (* inner axiom *) still comment *)\nfree c: channel.\nprocess 0\n").is_ok());
    assert!(validate_proverif_model("free c: channel. let x = \"axiom\" in out(c, x).\n").is_ok());
}

#[test]
fn collect_term_consts_exhaustive_includes_xor_and_all_nested_variants() {
    let mut consts = BTreeSet::new();
    let xor_term = SymTerm::Xor {
        lhs: Box::new(SymTerm::Const("c_xor_l".to_string())),
        rhs: Box::new(SymTerm::Const("c_xor_r".to_string())),
    };
    collect_term_consts(&xor_term, &mut consts);
    let adec_term = SymTerm::Adec {
        ct: Box::new(SymTerm::Const("c_adec_ct".to_string())),
        sk: Box::new(SymTerm::Const("c_adec_sk".to_string())),
    };
    collect_term_consts(&adec_term, &mut consts);
    let eq_term = SymTerm::Eq {
        lhs: Box::new(SymTerm::Const("c_eq_l".to_string())),
        rhs: Box::new(SymTerm::Const("c_eq_r".to_string())),
    };
    collect_term_consts(&eq_term, &mut consts);
    let if_step = RoleStep::If {
        cond: SymTerm::Const("c_if_cond".to_string()),
        then_steps: vec![RoleStep::Verify {
            cond: SymTerm::Const("c_verify".to_string()),
        }],
        else_steps: vec![RoleStep::Output {
            term: SymTerm::Const("c_else_out".to_string()),
        }],
    };
    collect_step_consts(&if_step, &mut consts);
    for expected in [
        "c_xor_l",
        "c_xor_r",
        "c_adec_ct",
        "c_adec_sk",
        "c_eq_l",
        "c_eq_r",
        "c_if_cond",
        "c_verify",
        "c_else_out",
    ] {
        assert!(consts.contains(expected), "missing {expected} in {consts:?}");
    }
}
