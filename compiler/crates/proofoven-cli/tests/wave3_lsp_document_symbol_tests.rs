use proofoven_cli::lsp::LspState;
use serde_json::{json, Value};

fn assert_valid_range_tree(sym: &Value) {
    let name = sym["name"].as_str().unwrap_or("<unnamed>");
    let rs = (
        sym["range"]["start"]["line"].as_u64().unwrap(),
        sym["range"]["start"]["character"].as_u64().unwrap(),
    );
    let re = (
        sym["range"]["end"]["line"].as_u64().unwrap(),
        sym["range"]["end"]["character"].as_u64().unwrap(),
    );
    let ss = (
        sym["selectionRange"]["start"]["line"].as_u64().unwrap(),
        sym["selectionRange"]["start"]["character"].as_u64().unwrap(),
    );
    let se = (
        sym["selectionRange"]["end"]["line"].as_u64().unwrap(),
        sym["selectionRange"]["end"]["character"].as_u64().unwrap(),
    );
    assert!(rs <= re, "inverted range on `{name}`: {rs:?} > {re:?}");
    assert!(
        ss <= se,
        "inverted selectionRange on `{name}`: {ss:?} > {se:?}"
    );
    assert!(
        rs <= ss && se <= re,
        "selectionRange {ss:?}..{se:?} not contained inside range {rs:?}..{re:?} for `{name}`"
    );

    if let Some(children) = sym["children"].as_array() {
        for child in children {
            assert_valid_range_tree(child);
            let cs = (
                child["range"]["start"]["line"].as_u64().unwrap(),
                child["range"]["start"]["character"].as_u64().unwrap(),
            );
            let ce = (
                child["range"]["end"]["line"].as_u64().unwrap(),
                child["range"]["end"]["character"].as_u64().unwrap(),
            );
            assert!(
                rs <= cs && ce <= re,
                "child `{}` range {cs:?}..{ce:?} not contained in parent `{name}` range {rs:?}..{re:?}",
                child["name"]
            );
        }
    }
}

fn open_doc(state: &mut LspState, uri: &str, text: &str) {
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
}

fn request_symbols(state: &mut LspState, id: u64, uri: &str) -> Vec<Value> {
    let (out, exit) = state.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": "textDocument/documentSymbol",
        "params": {
            "textDocument": { "uri": uri }
        }
    }));
    assert!(exit.is_none());
    assert_eq!(out.len(), 1);
    out[0]["result"]
        .as_array()
        .expect("documentSymbol result must be an array")
        .clone()
}

fn request_hover(state: &mut LspState, id: u64, uri: &str, line: usize, character: usize) -> Option<String> {
    let (out, exit) = state.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        }
    }));
    assert!(exit.is_none());
    assert_eq!(out.len(), 1);
    out[0]["result"]["contents"]["value"]
        .as_str()
        .map(str::to_string)
}

#[test]
fn lsp_initialize_advertises_document_symbol_provider() {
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
        out[0]["result"]["capabilities"]["documentSymbolProvider"],
        json!(true)
    );
    assert_eq!(
        out[0]["result"]["capabilities"]["hoverProvider"],
        json!(true)
    );
}

#[test]
fn lsp_document_symbol_returns_nested_scheme_methods_and_alias() {
    let src = "\
scheme MyShift:
  fn keygen() -> Z_26:
    k <-$ Z_26
    return k
  fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [c + k | c in pt]
  decrypt = encrypt^-1
";
    let uri = "file:///tmp/my_shift.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    let syms = request_symbols(&mut state, 2, uri);
    assert_eq!(syms.len(), 1);

    let scheme = &syms[0];
    assert_eq!(scheme["name"], "MyShift");
    assert_eq!(scheme["kind"], 11);
    assert_valid_range_tree(scheme);

    let children = scheme["children"].as_array().unwrap();
    let child_names: Vec<&str> = children
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert_eq!(child_names, vec!["keygen", "encrypt", "decrypt"]);

    // Methods inside scheme have kind 6 (Method) and signature details
    assert_eq!(children[0]["kind"], 6);
    assert_eq!(children[0]["detail"], "() -> Z_26");
    assert_eq!(children[1]["kind"], 6);
    assert_eq!(children[1]["detail"], "(pt: Z_26[*], k: Z_26) -> Z_26[*]");
    assert_eq!(children[2]["kind"], 6);
    assert_eq!(children[2]["detail"], "= encrypt^-1");
}

#[test]
fn lsp_document_symbol_handles_shorthand_scheme_methods_and_hover() {
    let shorthand_src = "\
scheme MyShift is SymEnc:
  keygen() -> Z_26:
    k <-$ Z_26
    return k
  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [c + k | c in pt]
  decrypt = encrypt^-1

test \"shorthand_roundtrip\":
  k = MyShift.keygen()
  ct = MyShift.encrypt([1, 2], k)
  pt = MyShift.decrypt(ct, k)
";
    let parsed = proofoven_syntax::parse(shorthand_src);
    assert!(
        parsed.is_ok(),
        "expected Track 1 shorthand scheme syntax to parse cleanly: {:?}",
        parsed.err()
    );

    let uri = "file:///tmp/my_shift_shorthand.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, shorthand_src);

    let syms = request_symbols(&mut state, 2, uri);
    assert_eq!(syms.len(), 2);
    let scheme = &syms[0];
    assert_eq!(scheme["name"], "MyShift");
    assert_eq!(scheme["detail"], "is SymEnc");
    assert_valid_range_tree(scheme);

    let children = scheme["children"].as_array().unwrap();
    let names: Vec<&str> = children
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, vec!["keygen", "encrypt", "decrypt"]);
    assert_eq!(children[0]["kind"], 6);
    assert_eq!(children[0]["detail"], "() -> Z_26");
    assert_eq!(children[1]["kind"], 6);
    assert_eq!(children[1]["detail"], "(pt: Z_26[*], k: Z_26) -> Z_26[*]");
    assert_eq!(children[2]["kind"], 6);
    assert_eq!(children[2]["detail"], "= encrypt^-1");

    // Hover on MyShift.encrypt & MyShift.decrypt with shorthand methods + SchemeAlias
    let enc_col = shorthand_src.lines().nth(10).unwrap().find("encrypt").unwrap() + 2;
    let enc_hover = request_hover(&mut state, 3, uri, 10, enc_col)
        .expect("hover on shorthand MyShift.encrypt");
    assert!(
        enc_hover.contains("```oven\nMyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]\n```"),
        "unexpected hover:\n{enc_hover}"
    );
    assert!(enc_hover.contains("SymEnc"));

    let dec_col = shorthand_src.lines().nth(11).unwrap().find("decrypt").unwrap() + 2;
    let dec_hover = request_hover(&mut state, 4, uri, 11, dec_col)
        .expect("hover on shorthand MyShift.decrypt");
    assert!(
        dec_hover.contains("```oven\nMyShift.decrypt = encrypt^-1\n```"),
        "unexpected hover:\n{dec_hover}"
    );
}

#[test]
fn lsp_document_symbol_returns_nested_module_hierarchy_and_valid_ranges() {
    let src = "\
module CryptoSuite:
  const ROUNDS: Nat = 10
  type Block = Bits(128)
  struct Pair:
    a: Nat
    b: Nat
  enum Mode:
    Ecb
    Ctr
  scheme MiniEnc:
    fn encrypt(m: Bits(8), k: Bits(8)) -> Bits(8):
      return m xor k
    decrypt = encrypt^-1
  fn helper(x: Nat) -> Nat:
    return x + 1
  functionality F_Demo:
    parties: [Alice, Bob]
    on input(x):
      output x
  protocol P_Demo realizes F_Demo:
    party Alice:
      output 1
  theorem demo_thm
    claim: Real_Demo ~=_c Ideal_Demo
  proof:
    Real_Demo
      ~> Ideal_Demo by admit
  test \"smoke\":
    assert(true)
";
    let parsed = proofoven_syntax::parse(src);
    assert!(parsed.is_ok(), "CryptoSuite parse error: {:?}", parsed.err());
    let uri = "file:///tmp/crypto_suite.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    let syms = request_symbols(&mut state, 3, uri);
    assert_eq!(syms.len(), 1);
    let module = &syms[0];
    assert_eq!(module["name"], "CryptoSuite");
    assert_eq!(module["kind"], 2);
    assert_valid_range_tree(module);

    let children = module["children"].as_array().unwrap();
    let names: Vec<&str> = children
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        vec![
            "ROUNDS",
            "Block",
            "Pair",
            "Mode",
            "MiniEnc",
            "helper",
            "F_Demo",
            "P_Demo",
            "demo_thm",
            "smoke",
        ]
    );

    // Top-level (module-level) fn is kind 12 (Function), while scheme method is kind 6 (Method).
    let helper = children.iter().find(|c| c["name"] == "helper").unwrap();
    assert_eq!(helper["kind"], 12);
    assert_eq!(helper["detail"], "(x: Nat) -> Nat");

    let mini = children.iter().find(|c| c["name"] == "MiniEnc").unwrap();
    assert_eq!(mini["kind"], 11);
    let mini_children = mini["children"].as_array().unwrap();
    assert_eq!(mini_children.len(), 2);
    assert_eq!(mini_children[0]["name"], "encrypt");
    assert_eq!(mini_children[0]["kind"], 6);
    assert_eq!(mini_children[1]["name"], "decrypt");
    assert_eq!(mini_children[1]["detail"], "= encrypt^-1");
}

#[test]
fn lsp_hover_shows_scheme_qualified_method_signature_and_alias_rhs() {
    let src = "\
scheme MyShift:
  fn keygen() -> Z_26:
    k <-$ Z_26
    return k
  fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [c + k | c in pt]
  decrypt = encrypt^-1

test \"roundtrip\":
  k = MyShift.keygen()
  ct = MyShift.encrypt([1, 2], k)
  pt = MyShift.decrypt(ct, k)
";
    let uri = "file:///tmp/hover_shift.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    // Line 10: `  ct = MyShift.encrypt([1, 2], k)` -> hover over `encrypt`
    let enc_col = src
        .lines()
        .nth(10)
        .unwrap()
        .find("encrypt")
        .unwrap()
        + 2;
    let enc_hover = request_hover(&mut state, 10, uri, 10, enc_col)
        .expect("hover on MyShift.encrypt should return markdown");
    assert!(
        enc_hover.contains("```oven\nMyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]\n```"),
        "expected scheme-qualified signature, got:\n{enc_hover}"
    );

    // Line 11: `  pt = MyShift.decrypt(ct, k)` -> hover over `decrypt`
    let dec_col = src
        .lines()
        .nth(11)
        .unwrap()
        .find("decrypt")
        .unwrap()
        + 2;
    let dec_hover = request_hover(&mut state, 11, uri, 11, dec_col)
        .expect("hover on MyShift.decrypt should return markdown");
    assert!(
        dec_hover.contains("```oven\nMyShift.decrypt = encrypt^-1\n```"),
        "expected scheme alias RHS, got:\n{dec_hover}"
    );

    // Line 4: `  fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:` -> hover inside scheme
    let def_col = src
        .lines()
        .nth(4)
        .unwrap()
        .find("encrypt")
        .unwrap()
        + 1;
    let inside_hover = request_hover(&mut state, 12, uri, 4, def_col)
        .expect("hover on encrypt inside scheme MyShift should return markdown");
    assert!(
        inside_hover.contains("```oven\nMyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]\n```"),
        "expected scheme-qualified signature inside scheme, got:\n{inside_hover}"
    );
}

#[test]
fn lsp_document_symbol_covers_all_top_decl_kinds() {
    let src = "\
algebra G: PrimeOrderGroup(256)
sbox Sub(x: Byte) -> Byte:
  return x
stub HashFn:
  properties: [CRHF]
oracle H(x: Bits(256)):
  return x
assumption DDH(G):
  x = 1
game Real_G:
  return 1
reduction Red_G(ch) for DDH(G):
  return ch
simulator Sim_G for P_G realizing F_G:
  return 1
lemma helper_lem
  claim: Real_G ~=_c Ideal_G
proof:
  Real_G
    ~> Ideal_G by admit
scenario \"demo_scen\" for P_G:
  assert(true)
property \"demo_prop\":
  assert(true)
bench \"demo_bench\":
  x = 1
";
    let parsed = proofoven_syntax::parse(src);
    assert!(parsed.is_ok(), "parse error: {:?}", parsed.err());
    let uri = "file:///tmp/all_decls.oven";
    let mut state = LspState::default();
    open_doc(&mut state, uri, src);

    let syms = request_symbols(&mut state, 20, uri);
    for sym in &syms {
        assert_valid_range_tree(sym);
    }
    let names: Vec<&str> = syms.iter().map(|s| s["name"].as_str().unwrap()).collect();
    assert_eq!(
        names,
        vec![
            "G",
            "Sub",
            "HashFn",
            "H",
            "DDH",
            "Real_G",
            "Red_G",
            "Sim_G",
            "helper_lem",
            "demo_scen",
            "demo_prop",
            "demo_bench",
        ]
    );
}
