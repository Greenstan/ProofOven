use crate::common::emit_io_error;
use crate::render::{render_card, RenderConfig};
use std::fs;
use std::path::PathBuf;

pub fn cmd_init(name: &str, template: &str, cfg: &RenderConfig) -> i32 {
    let template_norm = template.trim().to_ascii_lowercase();
    if !matches!(template_norm.as_str(), "protocol" | "cipher" | "pqc" | "zkp") {
        emit_io_error(
            "init",
            &format!(
                "unknown --template `{template}` (expected protocol|cipher|pqc|zkp)"
            ),
            cfg,
        );
        return 1;
    }
    let dir = PathBuf::from(name);
    if let Err(e) = fs::create_dir_all(&dir) {
        emit_io_error(name, &format!("failed to create directory `{name}`: {e}"), cfg);
        return 1;
    }

    let proj_name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or(name);
    let safe_ident: String = proj_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let toml_content = format!(
        r#"# ProofOven Kitchen Manifest (.kitchen — TOML syntax)

[project]
name = "{proj_name}"
version = "0.1.0"
edition = "2026"
license = "MIT"
level = "L1"
entry = "{proj_name}.oven"
src_dirs = ["."]
test_dirs = ["."]

[security]
target_bits = 128
metric = "br-fixed"
quantum = false
strict = false
falsify_budget_secs = 15

[exec]
seed = "0x50524F4F46303031"
device = "auto"
threads = 0
max_steps = 0                   # 0 = unlimited (native CLI); set e.g. 20_000_000 for CI sandboxing
property_trials = 1_000
allow_io_dirs = ["."]

[cook.latex]
out_dir = "target/oven/latex"
style = "cryptocode"
bib = true
strict_camera_ready = false

[cook.lean]
out_dir = "target/oven/lean"
kernel_version = "0.1.0"

[lint]
deny_warnings = false
ascii_only = true
require_domain_sep = true
warn_bigo_mismatch = true

[solvers]
timeout_secs = 30
max_memory_mib = 4096
cache = true
tier2_packs = []

[profile.camera-ready]
level = "L3"
strict = true
deny_warnings = true
strict_camera_ready = true
falsify_budget_secs = 120
"#
    );

    let oven_content = match template_norm.as_str() {
        "pqc" => format!(
            r#"// {name} — ProofOven post-quantum ML-KEM starter
level L1
import std.crypto.MLKEM

test "{name} ML-KEM-768 round-trip":
  kp = MLKEM.keygen(768)
  pk = kp[0]
  sk = kp[1]
  enc = MLKEM.encaps(pk)
  ct = enc[0]
  ss_enc = enc[1]
  ss_dec = MLKEM.decaps(sk, ct)
  assert(ss_enc == ss_dec, "ML-KEM shared secret mismatch")
"#
        ),
        "cipher" => format!(
            r#"// {name} — ProofOven symmetric cipher starter
level L1

fn xor_enc(pt: Byte[*], key: Byte[*]) -> Byte[*]:
  return bytes([ pt[i] xor key[i % len(key)] | i in 0..len(pt) ])

test "{name} round-trip":
  pt = hex"01020304"
  k = hex"2a07"
  assert(xor_enc(xor_enc(pt, k), k) == pt, "xor must invert itself")
"#
        ),
        "zkp" => format!(
            r#"// {name} — ProofOven zk_tx starter
level L1
import std.hash.SHA256

zk_tx {safe_ident}_Transfer(commitment: Bits(256))
  private: (preimage: Bits(256))
  require:
    SHA256(preimage) == commitment

test "{name} sanity":
  assert(1 + 1 == 2)
"#
        ),
        _ => format!(
            r#"// {name} — ProofOven protocol starter
level L1

functionality F_{safe_ident}:
  parties: A, B
  on input(A, Msg(x)):
    deliver(B, Msg(x))

protocol {safe_ident}
  realizes F_{safe_ident}
:
  round 1:
    A -> B: x
    B: output x

test "{name} sanity":
  assert(1 + 1 == 2)
"#
        ),
    };

    let gitignore_content = "target/\n.proofoven/\n*.oventrace.jsonl\n";
    let main_oven = dir.join(format!("{proj_name}.oven"));
    let toml_path = dir.join("ProofOven.kitchen");
    let gi_path = dir.join(".gitignore");

    for (p, content) in [
        (&toml_path, toml_content.as_str()),
        (&main_oven, oven_content.as_str()),
        (&gi_path, gitignore_content),
    ] {
        if let Err(e) = fs::write(p, content) {
            emit_io_error(&p.display().to_string(), &format!("write failed: {e}"), cfg);
            return 1;
        }
    }

    if cfg.is_sarif() {
        cfg.print_json(&crate::sarif::build_sarif(
            "init",
            &main_oven.display().to_string(),
            &oven_content,
            &[],
        ));
    } else if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "name": name,
            "template": template,
            "files": [
                toml_path.display().to_string(),
                main_oven.display().to_string(),
                gi_path.display().to_string(),
            ],
        }));
    } else {
        let sec = vec![
            format!("Project   {}", cfg.bold(name)),
            format!("Template  {template}"),
            format!("Created   {}", toml_path.display()),
            format!("Created   {}", main_oven.display()),
            format!("Created   {}", gi_path.display()),
            String::new(),
            format!("Next: oven check {}", main_oven.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Init",
                &cfg.emerald("✓ READY"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}
