use proofoven_cli::lsp::LspState;
use proofoven_syntax::TopDecl;
use serde_json::{json, Value};

fn open_doc(state: &mut LspState, uri: &str, text: &str) -> Vec<Value> {
    let (out, exit) = state.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "proofoven",
                "version": 1,
                "text": text,
            }
        }
    }));
    assert!(exit.is_none());
    assert_eq!(out.len(), 1);
    assert_eq!(out[0]["method"], "textDocument/publishDiagnostics");
    out[0]["params"]["diagnostics"]
        .as_array()
        .cloned()
        .unwrap_or_default()
}

fn request_code_actions(
    state: &mut LspState,
    id: u64,
    uri: &str,
    start_line: usize,
    start_char: usize,
    end_line: usize,
    end_char: usize,
    only: Option<&[&str]>,
) -> Vec<Value> {
    let mut context = json!({ "diagnostics": [] });
    if let Some(kinds) = only {
        context["only"] = json!(kinds);
    }
    let (out, exit) = state.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": "textDocument/codeAction",
        "params": {
            "textDocument": { "uri": uri },
            "range": {
                "start": { "line": start_line, "character": start_char },
                "end": { "line": end_line, "character": end_char },
            },
            "context": context,
        }
    }));
    assert!(exit.is_none());
    assert_eq!(out.len(), 1);
    out[0]["result"]
        .as_array()
        .expect("codeAction result must be an array")
        .clone()
}

fn lsp_pos_to_byte_offset(source: &str, target_line: usize, target_char: usize) -> usize {
    let mut line = 0usize;
    let mut col = 0usize;
    for (byte_idx, ch) in source.char_indices() {
        if line == target_line && col == target_char {
            return byte_idx;
        }
        if ch == '\n' {
            if line == target_line {
                return byte_idx;
            }
            line += 1;
            col = 0;
        } else {
            col += 1;
        }
    }
    source.len()
}

fn apply_workspace_edit(source: &str, uri: &str, action: &Value) -> String {
    let edits = action["edit"]["changes"][uri]
        .as_array()
        .expect("WorkspaceEdit must contain changes for uri");
    assert!(!edits.is_empty(), "WorkspaceEdit must contain at least one TextEdit");

    let mut resolved: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            let sl = e["range"]["start"]["line"].as_u64().unwrap() as usize;
            let sc = e["range"]["start"]["character"].as_u64().unwrap() as usize;
            let el = e["range"]["end"]["line"].as_u64().unwrap() as usize;
            let ec = e["range"]["end"]["character"].as_u64().unwrap() as usize;
            let start = lsp_pos_to_byte_offset(source, sl, sc);
            let end = lsp_pos_to_byte_offset(source, el, ec);
            assert!(start <= end, "inverted TextEdit range: {start} > {end}");
            let new_text = e["newText"].as_str().unwrap();
            (start, end, new_text)
        })
        .collect();

    // Apply in reverse offset order as required by LSP.
    resolved.sort_by(|a, b| b.0.cmp(&a.0));
    let mut result = source.to_string();
    for (start, end, new_text) in resolved {
        result.replace_range(start..end, new_text);
    }
    result
}

#[test]
fn lsp_initialize_advertises_code_action_provider() {
    let mut state = LspState::default();
    let (out, exit) = state.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "capabilities": {} }
    }));
    assert!(exit.is_none());
    assert_eq!(out.len(), 1);
    assert_eq!(
        out[0]["result"]["capabilities"]["codeActionProvider"],
        json!({
            "codeActionKinds": ["refactor.rewrite", "quickfix"]
        })
    );
}

#[test]
fn lsp_code_action_groups_encrypt_decrypt_pair_into_scheme() {
    let src = "\
fn my_shift_encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  return [c + k | c in pt]

fn my_shift_decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
  return [c - k | c in ct]
";
    let uri = "file:///tmp/my_shift_pair.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    // Cursor on my_shift_encrypt (line 0)
    let actions_enc = request_code_actions(&mut state, 2, uri, 0, 5, 0, 5, None);
    assert_eq!(actions_enc.len(), 1, "expected 1 action, got: {actions_enc:?}");
    let action = &actions_enc[0];
    assert_eq!(action["title"], "Group into `scheme MyShift`");
    assert_eq!(action["kind"], "refactor.rewrite");

    // Cursor on my_shift_decrypt (line 4, inside body) also triggers the same action
    let actions_dec = request_code_actions(&mut state, 3, uri, 4, 4, 4, 4, None);
    assert_eq!(actions_dec.len(), 1);
    assert_eq!(actions_dec[0]["title"], "Group into `scheme MyShift`");

    // Applying the WorkspaceEdit produces valid ProofOven code with scheme MyShift
    let edited = apply_workspace_edit(src, uri, action);
    let ast = proofoven_syntax::parse(&edited)
        .unwrap_or_else(|errs| panic!("edited source failed to parse:\n{edited}\nerrs: {errs:?}"));
    assert_eq!(ast.items.len(), 1, "expected single scheme decl:\n{edited}");
    match &ast.items[0].node {
        TopDecl::Scheme { name, body, .. } => {
            assert_eq!(name, "MyShift");
            let method_names: Vec<&str> = body
                .iter()
                .filter_map(|item| match &item.node {
                    TopDecl::Fn { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .collect();
            assert_eq!(method_names, vec!["encrypt", "decrypt"]);
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}\nsource:\n{edited}"),
    }
}

#[test]
fn lsp_code_action_groups_keygen_encrypt_decrypt_triple_into_scheme() {
    let src = "\
fn my_shift_keygen() -> Z_26:
  k <-$ Z_26
  return k

fn my_shift_encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  return [c + k | c in pt]

fn my_shift_decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
  return [c - k | c in ct]
";
    let uri = "file:///tmp/my_shift_triple.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    // Cursor on my_shift_keygen (line 1)
    let actions = request_code_actions(&mut state, 4, uri, 1, 2, 1, 2, None);
    assert_eq!(actions.len(), 1, "expected 1 action, got: {actions:?}");
    let action = &actions[0];
    assert_eq!(action["title"], "Group into `scheme MyShift`");
    assert_eq!(action["kind"], "refactor.rewrite");

    let edited = apply_workspace_edit(src, uri, action);
    let ast = proofoven_syntax::parse(&edited)
        .unwrap_or_else(|errs| panic!("edited source failed to parse:\n{edited}\nerrs: {errs:?}"));
    assert_eq!(ast.items.len(), 1, "expected single scheme decl:\n{edited}");
    match &ast.items[0].node {
        TopDecl::Scheme { name, body, .. } => {
            assert_eq!(name, "MyShift");
            let method_names: Vec<&str> = body
                .iter()
                .filter_map(|item| match &item.node {
                    TopDecl::Fn { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .collect();
            assert_eq!(method_names, vec!["keygen", "encrypt", "decrypt"]);
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}\nsource:\n{edited}"),
    }
}

#[test]
fn lsp_code_action_never_triggers_on_standalone_function_suffix() {
    let src = "\
fn frost_group_commitment_enc(x: Nat) -> Nat:
  return x + 1
";
    let uri = "file:///tmp/frost_standalone.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    let actions = request_code_actions(&mut state, 5, uri, 0, 5, 1, 10, None);
    assert!(
        actions.is_empty(),
        "standalone function with _enc suffix must produce ZERO code actions, got: {actions:?}"
    );
}

#[test]
fn lsp_code_action_offers_quickfix_for_impl_block() {
    let src = "\
impl Foo:
  fn encrypt(m: Bits(8), k: Bits(8)) -> Bits(8):
    return m xor k
";
    let uri = "file:///tmp/impl_foo.oven";
    let mut state = LspState::default();
    let diags = open_doc(&mut state, uri, src);
    assert!(
        diags.iter().any(|d| d["code"] == "W_IMPL_IGNORED"),
        "expected W_IMPL_IGNORED diagnostic on impl block, got: {diags:?}"
    );

    let actions = request_code_actions(&mut state, 6, uri, 0, 2, 0, 2, None);
    assert_eq!(actions.len(), 1, "expected 1 quickfix, got: {actions:?}");
    let action = &actions[0];
    assert_eq!(action["title"], "Convert `impl` block to `scheme`");
    assert_eq!(action["kind"], "quickfix");

    let edited = apply_workspace_edit(src, uri, action);
    let ast = proofoven_syntax::parse(&edited)
        .unwrap_or_else(|errs| panic!("edited impl->scheme failed to parse:\n{edited}\nerrs: {errs:?}"));
    assert_eq!(ast.items.len(), 1);
    match &ast.items[0].node {
        TopDecl::Scheme { name, body, .. } => {
            assert_eq!(name, "Foo");
            assert_eq!(body.len(), 1);
        }
        other => panic!("expected TopDecl::Scheme after quickfix, got {other:?}\nsource:\n{edited}"),
    }

    // Re-opening the edited document should no longer emit W_IMPL_IGNORED
    let post_diags = open_doc(&mut state, "file:///tmp/impl_foo_fixed.oven", &edited);
    assert!(
        !post_diags.iter().any(|d| d["code"] == "W_IMPL_IGNORED"),
        "W_IMPL_IGNORED should be gone after quickfix, got: {post_diags:?}"
    );
}

#[test]
fn lsp_code_action_preserves_interleaved_code_and_module_indentation() {
    let src = "\
module CryptoSuite:
  fn caesar_enc(x: Z_26, k: Z_26) -> Z_26:
    return x + k

  fn helper(n: Nat) -> Nat:
    return n + 1

  fn caesar_dec(y: Z_26, k: Z_26) -> Z_26:
    return y - k
";
    let uri = "file:///tmp/interleaved_module.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    // Cursor on caesar_enc (line 1)
    let actions = request_code_actions(&mut state, 7, uri, 1, 6, 1, 6, None);
    assert_eq!(actions.len(), 1, "expected 1 action, got: {actions:?}");
    assert_eq!(actions[0]["title"], "Group into `scheme Caesar`");

    let edited = apply_workspace_edit(src, uri, &actions[0]);
    let ast = proofoven_syntax::parse(&edited)
        .unwrap_or_else(|errs| panic!("edited module failed to parse:\n{edited}\nerrs: {errs:?}"));
    assert_eq!(ast.items.len(), 1);
    match &ast.items[0].node {
        TopDecl::Module { name, body, .. } => {
            assert_eq!(name, "CryptoSuite");
            assert_eq!(body.len(), 2, "expected scheme Caesar + preserved helper:\n{edited}");
            match &body[0].node {
                TopDecl::Scheme { name, body, .. } => {
                    assert_eq!(name, "Caesar");
                    let names: Vec<&str> = body
                        .iter()
                        .filter_map(|d| match &d.node {
                            TopDecl::Fn { name, .. } => Some(name.as_str()),
                            _ => None,
                        })
                        .collect();
                    assert_eq!(names, vec!["encrypt", "decrypt"]);
                }
                other => panic!("expected scheme Caesar first, got {other:?}"),
            }
            match &body[1].node {
                TopDecl::Fn { name, .. } => assert_eq!(name, "helper"),
                other => panic!("expected preserved fn helper second, got {other:?}"),
            }
        }
        other => panic!("expected TopDecl::Module, got {other:?}"),
    }
}

#[test]
fn lsp_code_action_supports_all_partner_role_families_and_kind_filter() {
    let src = "\
fn schnorr_sign(m: Nat, sk: Nat) -> Nat:
  return m + sk

fn schnorr_verify(m: Nat, sig: Nat, pk: Nat) -> Bool:
  return sig == m + pk

fn poly_tag(m: Nat, k: Nat) -> Nat:
  return m + k

fn poly_verify(m: Nat, t: Nat, k: Nat) -> Bool:
  return t == m + k

fn b64_encode(x: Nat) -> Nat:
  return x

fn b64_decode(x: Nat) -> Nat:
  return x

fn kyber_encaps(pk: Nat) -> Nat:
  return pk

fn kyber_decaps(ct: Nat, sk: Nat) -> Nat:
  return ct + sk
";
    let uri = "file:///tmp/all_roles.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    let cases = [
        (0usize, "Group into `scheme Schnorr`", "Schnorr", vec!["sign", "verify_sig"]),
        (6usize, "Group into `scheme Poly`", "Poly", vec!["tag", "verify_tag"]),
        (12usize, "Group into `scheme B64`", "B64", vec!["encode", "decode"]),
        (18usize, "Group into `scheme Kyber`", "Kyber", vec!["encapsulate", "decapsulate"]),
    ];

    for (idx, (line, expected_title, expected_scheme, expected_methods)) in cases.into_iter().enumerate() {
        let actions = request_code_actions(&mut state, 100 + idx as u64, uri, line, 3, line, 3, None);
        assert_eq!(actions.len(), 1, "line {line}: got {actions:?}");
        assert_eq!(actions[0]["title"], expected_title);
        let edited = apply_workspace_edit(src, uri, &actions[0]);
        let ast = proofoven_syntax::parse(&edited)
            .unwrap_or_else(|errs| panic!("failed to parse edit for {expected_scheme}:\n{edited}\nerrs: {errs:?}"));
        let found = ast.items.iter().find_map(|item| match &item.node {
            TopDecl::Scheme { name, body, .. } if name == expected_scheme => {
                let ms: Vec<&str> = body
                    .iter()
                    .filter_map(|d| match &d.node {
                        TopDecl::Fn { name, .. } => Some(name.as_str()),
                        _ => None,
                    })
                    .collect();
                Some(ms)
            }
            _ => None,
        });
        assert_eq!(found, Some(expected_methods));
    }

    // Filtering by only=["quickfix"] suppresses refactor.rewrite actions
    let filtered = request_code_actions(&mut state, 200, uri, 0, 3, 0, 3, Some(&["quickfix"]));
    assert!(filtered.is_empty(), "expected quickfix filter to exclude refactor.rewrite");
}

#[test]
fn lsp_code_action_converts_impl_kind_for_target_to_scheme_is_kind() {
    let src = "\
impl SymEnc for MyCipher:
  fn encrypt(m: Bits(8), k: Bits(8)) -> Bits(8):
    return m xor k
  fn decrypt(c: Bits(8), k: Bits(8)) -> Bits(8):
    return c xor k
";
    let uri = "file:///tmp/impl_symenc.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    let actions = request_code_actions(&mut state, 201, uri, 0, 0, 0, 0, Some(&["quickfix"]));
    assert_eq!(actions.len(), 1, "expected 1 quickfix, got: {actions:?}");
    assert_eq!(actions[0]["title"], "Convert `impl` block to `scheme`");
    assert_eq!(actions[0]["kind"], "quickfix");

    let edited = apply_workspace_edit(src, uri, &actions[0]);
    let ast = proofoven_syntax::parse(&edited)
        .unwrap_or_else(|errs| panic!("failed to parse edited impl:\n{edited}\nerrs: {errs:?}"));
    assert_eq!(ast.items.len(), 1);
    match &ast.items[0].node {
        TopDecl::Scheme {
            name, kinds, body, ..
        } => {
            assert_eq!(name, "MyCipher");
            assert_eq!(kinds, &vec!["SymEnc".to_string()]);
            assert_eq!(body.len(), 2);
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}\nsource:\n{edited}"),
    }
}

