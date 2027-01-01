use proofoven_cryptanalysis::AttackOptions;
use proofoven_cryptanalysis::targeted::{ConcreteTarget, KeyCandidate};
use proofoven_cryptanalysis::targeted_keys::load_rsa_key_file;
use proofoven_cryptanalysis::targeted_oven::{
    TargetDocument,
    TraceMetaV2,
    extract_targets_from_oven,
    extract_targets_from_trace,
    load_target_document,
};
use proofoven_eval::EvalOptions;
use std::fs;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};


pub(super) struct ConcreteRequest {
    pub(super) targets: Vec<ConcreteTarget>,
    pub(super) candidates: Option<Vec<KeyCandidate>>,
    pub(super) source_label: String,
    pub(super) source_kind: &'static str,
    pub(super) trace_meta: Option<TraceMetaV2>,
}

pub(super) fn parse_param_overrides(raw: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for item in raw {
        let Some((k, v)) = item.split_once('=') else {
            return Err(format!(
                "invalid --param `{item}` (expected KEY=VALUE)"
            ));
        };
        let key = k.trim();
        if key.is_empty() {
            return Err(format!("invalid --param `{item}` (empty key)"));
        }
        out.insert(key.to_string(), v.trim().to_string());
    }
    Ok(out)
}

fn extract_from_oven_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    attack_opts: AttackOptions,
) -> Result<proofoven_cryptanalysis::targeted_oven::OvenExtraction, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `.oven` file `{}`: {e}", path.display()))?;
    let ast = proofoven_syntax::parse(&source).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse `{}`: {joined}", path.display())
    })?;
    let base_dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    let opts = EvalOptions {
        seed: attack_opts.seed,
        base_dir,
        ..EvalOptions::default()
    };
    extract_targets_from_oven(&ast, opts, selector, params)
}

fn load_target_json_request(path: &Path, params: &BTreeMap<String, String>) -> Result<ConcreteRequest, String> {
    let doc: TargetDocument = load_target_document(path, params)?;
    if doc.targets.is_empty() {
        return Err(format!("target file `{}` contains no targets", path.display()));
    }
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "target_json",
        trace_meta: None,
    })
}

fn load_key_file_request(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let doc = load_rsa_key_file(path, params)?;
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "key_file",
        trace_meta: None,
    })
}

fn trace_request_from_path(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let (extraction, meta) = extract_targets_from_trace(path, params)?;
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: "trace",
        trace_meta: meta,
    })
}

fn oven_request_from_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    attack_opts: AttackOptions,
) -> Result<ConcreteRequest, String> {
    let extraction = extract_from_oven_path(path, selector, params, attack_opts)?;
    if extraction.targets.is_empty() {
        return Err(format!(
            "no concrete Mode-B target found in `{}`",
            path.display()
        ));
    }
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: if selector.is_some() { "oven_selector" } else { "oven" },
        trace_meta: None,
    })
}

fn auto_target_json(file: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = file {
        let parent = p.parent().unwrap_or_else(|| Path::new(""));
        let candidate = if parent.as_os_str().is_empty() {
            PathBuf::from("target.json")
        } else {
            parent.join("target.json")
        };
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let cwd = PathBuf::from("target.json");
    if cwd.is_file() {
        return Some(cwd);
    }
    None
}

fn is_json_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "json"
    )
}

fn is_trace_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "jsonl"
    )
}

pub(super) fn resolve_concrete_request(
    file: Option<&Path>,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params: &BTreeMap<String, String>,
    select_key_requested: bool,
    allow_auto_target_json: bool,
    attack_opts: AttackOptions,
) -> Result<Option<ConcreteRequest>, String> {
    if let Some(trace_path) = from_trace {
        if target.is_some() {
            return Err("`--target` and `--from-trace` cannot be combined".to_string());
        }
        return Ok(Some(trace_request_from_path(trace_path, params)?));
    }

    if let Some(target_raw) = target {
        let target_path = Path::new(target_raw);
        if target_path.is_file() {
            if is_json_path(target_path) {
                return Ok(Some(load_target_json_request(target_path, params)?));
            }
            if is_trace_path(target_path) {
                return Ok(Some(trace_request_from_path(target_path, params)?));
            }
            if target_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    target_path,
                    None,
                    params,
                    attack_opts,
                )?));
            }
            return Ok(Some(load_key_file_request(target_path, params)?));
        }
        if is_json_path(target_path) {
            return Err(format!(
                "target file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        if is_trace_path(target_path) {
            return Err(format!(
                "trace file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        let Some(oven_path) = file else {
            return Err(format!(
                "`--target {target_raw}` is a `.oven` symbol/scenario selector, but no `.oven` file was supplied"
            ));
        };
        return Ok(Some(oven_request_from_path(
            oven_path,
            Some(target_raw),
            params,
            attack_opts,
        )?));
    }

    if let Some(f) = file {
        if f.is_file() && is_json_path(f) {
            return Ok(Some(load_target_json_request(f, params)?));
        }
        if f.is_file() && is_trace_path(f) {
            return Ok(Some(trace_request_from_path(f, params)?));
        }
        if f.is_file()
            && !f
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
        {
            return Ok(Some(load_key_file_request(f, params)?));
        }
    }

    if allow_auto_target_json
        && let Some(auto) = auto_target_json(file)
    {
        return Ok(Some(load_target_json_request(&auto, params)?));
    }

    if select_key_requested {
        if let Some(oven_path) = file {
            if oven_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    oven_path,
                    None,
                    params,
                    attack_opts,
                )?));
            }
        }
        return Err(
            "`--select-key` requires a target.json with `candidates`, a `--target`, a `--from-trace`, or an `.oven` file with concrete key targets"
                .to_string(),
        );
    }

    if !params.is_empty() {
        return Err(
            "`--param` requires a concrete target source (`--target`, `--from-trace`, positional target.json, or target.json next to the `.oven`/cwd)"
                .to_string(),
        );
    }

    Ok(None)
}
