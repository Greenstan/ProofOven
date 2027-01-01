//! Wave 4 Track 4 tests: `std.notions` & `std.assump` v1 `.oven` library
//! (Spec 15 Sec. 3.3 & Sec. 8 Wave 4).

use std::collections::HashSet;

use proofoven_prover::{
    lookup_std_assumption, lookup_std_notion, notions_for_scheme_kind, parse_std_assumption,
    parse_std_notion, STD_ASSUMPTIONS_V1, STD_ASSUMP_DDH_SRC, STD_NOTIONS_V1,
    STD_NOTION_IND_CPA_SRC,
};
use proofoven_syntax::keywords::SCHEME_KINDS;
use proofoven_syntax::{parse, TopDecl};

#[test]
fn v1_catalog_counts_and_unique_names() {
    assert_eq!(STD_NOTIONS_V1.len(), 17, "expected 17 v1 std.notions entries (incl. IND_EAV, OT_IND)");
    assert_eq!(
        STD_ASSUMPTIONS_V1.len(),
        8,
        "expected 8 v1 std.assump entries"
    );

    let notion_names: HashSet<&str> = STD_NOTIONS_V1.iter().map(|n| n.name).collect();
    assert_eq!(notion_names.len(), STD_NOTIONS_V1.len());

    let assump_names: HashSet<&str> = STD_ASSUMPTIONS_V1.iter().map(|a| a.name).collect();
    assert_eq!(assump_names.len(), STD_ASSUMPTIONS_V1.len());

    // Existing Slice 1 embedded constants stay synced with the v1 catalog.
    assert_eq!(
        lookup_std_notion("IND_CPA").unwrap().source,
        STD_NOTION_IND_CPA_SRC
    );
    assert_eq!(
        lookup_std_assumption("DDH").unwrap().source,
        STD_ASSUMP_DDH_SRC
    );
}

#[test]
fn every_v1_notion_is_ascii_parses_cleanly_and_declares_games() {
    for spec in STD_NOTIONS_V1 {
        assert!(
            spec.source.is_ascii(),
            "std.notions.{} must be 100% keyboard ASCII",
            spec.name
        );
        assert!(
            !spec.advantage_formula.is_empty() && spec.advantage_formula.is_ascii(),
            "std.notions.{} advantage_formula must be non-empty ASCII",
            spec.name
        );

        let direct = parse(spec.source).unwrap_or_else(|errs| {
            panic!("std.notions.{} failed to parse: {:?}", spec.name, errs)
        });
        let via_helper = parse_std_notion(spec.name).unwrap_or_else(|e| {
            panic!("parse_std_notion({}) failed: {}", spec.name, e)
        });
        assert_eq!(direct.items.len(), via_helper.items.len());

        let games: Vec<(&String, usize, usize)> = direct
            .items
            .iter()
            .filter_map(|it| match &it.node {
                TopDecl::Game {
                    name, params, body, ..
                } => Some((name, params.len(), body.len())),
                _ => None,
            })
            .collect();

        assert!(
            !games.is_empty(),
            "std.notions.{} must declare at least one TopDecl::Game",
            spec.name
        );
        for (gname, param_count, body_len) in &games {
            assert!(
                *param_count >= 1,
                "game `{}` in std.notions.{} must take at least an adversary parameter",
                gname,
                spec.name
            );
            assert!(
                *body_len >= 2,
                "game `{}` in std.notions.{} must have a non-trivial body",
                gname,
                spec.name
            );
        }
    }

    // Two-game indistinguishability notions (Real vs Ideal) must declare both games.
    for pair_notion in ["PRF", "PRP", "SPRP"] {
        let sf = parse_std_notion(pair_notion).unwrap();
        let game_names: Vec<&str> = sf
            .items
            .iter()
            .filter_map(|it| match &it.node {
                TopDecl::Game { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let real_name = format!("{pair_notion}_Real");
        let ideal_name = format!("{pair_notion}_Ideal");
        assert!(
            game_names.contains(&real_name.as_str()) && game_names.contains(&ideal_name.as_str()),
            "std.notions.{} must declare {} and {}, got {:?}",
            pair_notion,
            real_name,
            ideal_name,
            game_names
        );
    }
}

#[test]
fn every_v1_assumption_is_ascii_parses_cleanly_and_declares_assumption_games() {
    for spec in STD_ASSUMPTIONS_V1 {
        assert!(
            spec.source.is_ascii(),
            "std.assump.{} must be 100% keyboard ASCII",
            spec.name
        );
        assert!(!spec.family.is_empty() && spec.family.is_ascii());

        let direct = parse(spec.source).unwrap_or_else(|errs| {
            panic!("std.assump.{} failed to parse: {:?}", spec.name, errs)
        });
        let via_helper = parse_std_assumption(spec.name).unwrap_or_else(|e| {
            panic!("parse_std_assumption({}) failed: {}", spec.name, e)
        });
        assert_eq!(direct.items.len(), via_helper.items.len());

        let assump = direct.items.iter().find_map(|it| match &it.node {
            TopDecl::Assumption {
                name,
                params,
                body,
                games,
                ..
            } => Some((name, params, body, games)),
            _ => None,
        });

        let (decl_name, params, body, games) = assump.unwrap_or_else(|| {
            panic!(
                "std.assump.{} must declare a TopDecl::Assumption",
                spec.name
            )
        });
        assert_eq!(decl_name, spec.name);
        assert!(
            !params.is_empty(),
            "assumption `{}` must declare parameters",
            spec.name
        );
        assert!(
            !games.is_empty() || !body.is_empty(),
            "assumption `{}` must have non-empty games or body",
            spec.name
        );

        for g in games {
            match &g.node {
                TopDecl::Game { name, body, .. } => {
                    assert!(
                        !body.is_empty(),
                        "game `{}` inside assumption `{}` must have a non-empty body",
                        name,
                        spec.name
                    );
                }
                other => panic!(
                    "expected TopDecl::Game inside assumption `{}`, got {:?}",
                    spec.name, other
                ),
            }
        }
    }

    // Decisional assumptions declare both Real and Ideal games.
    for decisional in ["DDH", "LWE", "MLWE", "PRF", "PRP"] {
        let sf = parse_std_assumption(decisional).unwrap();
        let game_names: Vec<&str> = sf
            .items
            .iter()
            .filter_map(|it| match &it.node {
                TopDecl::Assumption { games, .. } => Some(games),
                _ => None,
            })
            .flatten()
            .filter_map(|g| match &g.node {
                TopDecl::Game { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        assert!(
            game_names.contains(&"Real") && game_names.contains(&"Ideal"),
            "decisional assumption `{}` must declare Real and Ideal games, got {:?}",
            decisional,
            game_names
        );
    }

    // Quantum-safety metadata matches Shor / post-quantum classification.
    assert!(!lookup_std_assumption("DDH").unwrap().quantum_safe);
    assert!(!lookup_std_assumption("CDH").unwrap().quantum_safe);
    assert!(!lookup_std_assumption("DLOG").unwrap().quantum_safe);
    assert!(!lookup_std_assumption("RSA").unwrap().quantum_safe);
    assert!(lookup_std_assumption("LWE").unwrap().quantum_safe);
    assert!(lookup_std_assumption("MLWE").unwrap().quantum_safe);
    assert!(lookup_std_assumption("PRF").unwrap().quantum_safe);
    assert!(lookup_std_assumption("PRP").unwrap().quantum_safe);
}

#[test]
fn applicable_kinds_are_valid_and_scheme_kind_queries_match_spec() {
    for spec in STD_NOTIONS_V1 {
        assert!(
            !spec.applicable_kinds.is_empty(),
            "std.notions.{} must declare at least one applicable scheme kind",
            spec.name
        );
        for &kind in spec.applicable_kinds {
            assert!(
                SCHEME_KINDS.contains(&kind) || kind == "Commit",
                "std.notions.{} references unknown kind `{}` (valid: {:?} or Commit)",
                spec.name,
                kind,
                SCHEME_KINDS
            );
        }
    }

    let names_for = |kind: &str| -> Vec<&'static str> {
        notions_for_scheme_kind(kind)
            .into_iter()
            .map(|n| n.name)
            .collect()
    };

    let pke = names_for("PKE");
    assert_eq!(pke, vec!["IND_CPA", "IND_CCA2", "OW_CPA"]);

    let sym = names_for("SymEnc");
    assert_eq!(sym, vec!["Sym_IND_CPA", "PRF", "INT_CTXT", "IND_EAV", "OT_IND"]);

    let aead = names_for("AEAD");
    assert_eq!(aead, vec!["Sym_IND_CPA", "PRF", "INT_CTXT", "IND_EAV", "OT_IND"]);

    let bc = names_for("BlockCipher");
    assert_eq!(bc, vec!["PRP", "SPRP"]);

    let kem = names_for("KEM");
    assert_eq!(kem, vec!["KEM_IND_CPA", "KEM_IND_CCA"]);

    let mac = names_for("MAC");
    assert!(mac.contains(&"EUF_CMA"));
    assert!(mac.contains(&"sUF_CMA"));

    let sig = names_for("Sig");
    assert!(sig.contains(&"EUF_CMA"));
    assert!(sig.contains(&"sUF_CMA"));

    let hash = names_for("Hash");
    assert_eq!(hash, vec!["CR"]);

    let commit = names_for("Commit");
    assert_eq!(commit, vec!["Hiding", "Binding"]);

    let commitment = names_for("Commitment");
    assert_eq!(commitment, vec!["Hiding", "Binding"]);
}

#[test]
fn lookup_normalization_and_unknown_errors() {
    assert_eq!(lookup_std_notion("IND-CPA").unwrap().name, "IND_CPA");
    assert_eq!(
        lookup_std_notion("std.notions.KEM_IND_CCA").unwrap().name,
        "KEM_IND_CCA"
    );
    assert_eq!(lookup_std_notion("suf_cma").unwrap().name, "sUF_CMA");
    assert_eq!(lookup_std_notion("INT_CTXT").unwrap().name, "INT_CTXT");
    assert_eq!(lookup_std_notion("INT-CTXT").unwrap().name, "INT_CTXT");
    assert_eq!(
        lookup_std_notion("std.notions.INT_CTXT").unwrap().name,
        "INT_CTXT"
    );
    assert!(lookup_std_notion("NOT_A_REAL_NOTION").is_none());
    assert!(parse_std_notion("NOT_A_REAL_NOTION").is_err());

    assert_eq!(lookup_std_assumption("DDH(G)").unwrap().name, "DDH");
    assert_eq!(
        lookup_std_assumption("std.assump.MLWE").unwrap().name,
        "MLWE"
    );
    assert_eq!(lookup_std_assumption("dlog").unwrap().name, "DLOG");
    assert!(lookup_std_assumption("FAKE_ASSUMP").is_none());
    assert!(parse_std_assumption("FAKE_ASSUMP").is_err());
}
