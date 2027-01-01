use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::*;

use super::registry::is_builtin_strategy_id;

// ---------------------------------------------------------------------------
// Dynamic `.oven` `detector` / `attack_model` plugin compiler & executor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub(super) enum DeclarativeRule {
    RequireVerify,
    RequireReplayGuard,
    MinSecParam { min: i128, strict: bool },
    ForbidPatterns(Vec<String>),
    ForbidAdmit,
}

#[derive(Debug, Clone)]
pub(super) struct OvenDeclarativeStrategy {
    pub(super) id: String,
    pub(super) pillar: String,
    pub(super) description: String,
    pub(super) code: String,
    pub(super) severity: String,
    pub(super) custom_message: Option<String>,
    pub(super) repair_hint: Option<String>,
    pub(super) target_filter: Option<String>,
    pub(super) enabled: bool,
    pub(super) rules: Vec<DeclarativeRule>,
}

/// Validate a plugin `on <ir_layer>` or `pillar` string against the closed layer enum.
/// Returns the canonical pillar name if valid, or `None` if empty or unknown.
pub fn validate_plugin_layer(ir_layer: &str) -> Option<&'static str> {
    match ir_layer.trim().to_ascii_lowercase().as_str() {
        "proto" | "protocol" | "protoir" => Some("protocol"),
        "sym" | "symmetric" | "symir" | "bitwordir" => Some("symmetric"),
        "nt" | "number_theory" | "number-theory" => Some("nt"),
        "alglatqir" | "lattice" => Some("lattice"),
        "zk" | "zkir" | "circuit" | "circuitir" => Some("zk"),
        "bv" | "bitvec" | "bitvector" => Some("bv"),
        "ros" => Some("ros"),
        "reduction" => Some("reduction"),
        "all" => Some("all"),
        _ => None,
    }
}

fn validate_plugin_severity(sev: &str) -> Option<&'static str> {
    match sev.trim().to_ascii_lowercase().as_str() {
        "error" => Some("error"),
        "warning" => Some("warning"),
        "info" => Some("info"),
        _ => None,
    }
}

pub(super) fn schema_error(span: Span, msg: impl Into<String>) -> DiagnosticEnvelope {
    DiagnosticEnvelope::error(
        "E_PLUGIN_INVALID_SCHEMA",
        OvenVerdict::Raw,
        span,
        msg,
    )
    .with_cause(BurnCause::SyntaxOrTypeError)
    .with_repair(
        "Use valid plugin schema keys (`code`, `severity`, `repair_hint`, `require_verify`, \
         `require_replay_guard`, `min_secparam`, `forbid_admit`, `forbid`, `message`, `id`, \
         `name`, `description`, `strategy`, `target`, `enabled`), closed severity \
         (`error` | `warning` | `info`), and a valid `on <layer>` target (`proto`, `sym`, `nt`, \
         `zk`, `bv`, `ros`, `reduction`, `all`, `ProtoIR`, `SymIR`, `ZkIR`, etc.).",
    )
}

pub(super) fn compile_oven_plugin_checked(
    name: &str,
    ir_layer: &str,
    body: &[Spanned<Stmt>],
    decl_span: Span,
    is_attack_model: bool,
) -> Result<OvenDeclarativeStrategy, Vec<DiagnosticEnvelope>> {
    let kind_label = if is_attack_model {
        "attack_model"
    } else {
        "detector"
    };
    let mut errors: Vec<DiagnosticEnvelope> = Vec::new();

    let mut pillar = match validate_plugin_layer(ir_layer) {
        Some(canon) => canon.to_string(),
        None => {
            let layer_desc = if ir_layer.trim().is_empty() {
                "missing `on <ir_layer>` target (empty layer)".to_string()
            } else {
                format!("unknown `on <ir_layer>` target `{ir_layer}`")
            };
            errors.push(schema_error(
                decl_span,
                format!(
                    "{kind_label} `{name}` has {layer_desc}; expected one of: \
                     proto, protocol, sym, symmetric, nt, number_theory, zk, circuit, bv, bitvec, \
                     ros, reduction, all (or ProtoIR, SymIR, BitWordIR, AlgLatQIR, ZkIR, CircuitIR)"
                ),
            ));
            String::new()
        }
    };

    let mut id = name.to_string();
    let mut description = format!("User-defined `.oven` {kind_label} `{name}` on {ir_layer}");
    let mut code = format!(
        "{}_{}",
        if is_attack_model { "E_ATK" } else { "E_DET" },
        name.to_ascii_uppercase()
    );
    let mut severity = if is_attack_model {
        "error".to_string()
    } else {
        "warning".to_string()
    };
    let mut custom_message: Option<String> = None;
    let mut repair_hint: Option<String> = None;
    let mut target_filter: Option<String> = None;
    let mut enabled = true;
    let mut rules: Vec<DeclarativeRule> = Vec::new();
    let mut forbid_patterns: Vec<String> = Vec::new();

    for stmt in body {
        match &stmt.node {
            Stmt::Assign {
                pattern: Pattern::Ident(key),
                value,
                ..
            } => {
                let k = key.to_ascii_lowercase();
                match k.as_str() {
                    "id" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => id = s.clone(),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `id` must be a non-empty string"
                            ),
                        )),
                    },
                    "name" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => {
                            if id == name {
                                id = s.clone();
                            }
                        }
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `name` must be a non-empty string"
                            ),
                        )),
                    },
                    "description" => match &value.node {
                        Expr::Str(s) => description = s.clone(),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `description` must be a string"
                            ),
                        )),
                    },
                    "code" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => code = s.clone(),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `code` must be a non-empty string"
                            ),
                        )),
                    },
                    "severity" => match &value.node {
                        Expr::Str(s) => match validate_plugin_severity(s) {
                            Some(canon) => severity = canon.to_string(),
                            None => errors.push(schema_error(
                                stmt.span,
                                format!(
                                    "{kind_label} `{name}`: invalid `severity` value `{s}`; \
                                     expected one of \"error\", \"warning\", \"info\""
                                ),
                            )),
                        },
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `severity` must be a string in \
                                 {{\"error\", \"warning\", \"info\"}}"
                            ),
                        )),
                    },
                    "pillar" => match &value.node {
                        Expr::Str(s) => match validate_plugin_layer(s) {
                            Some(canon) => pillar = canon.to_string(),
                            None => errors.push(schema_error(
                                stmt.span,
                                format!(
                                    "{kind_label} `{name}`: invalid `pillar` value `{s}`"
                                ),
                            )),
                        },
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `pillar` must be a valid layer string"
                            ),
                        )),
                    },
                    "message" => match &value.node {
                        Expr::Str(s) => custom_message = Some(s.clone()),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `message` must be a string"),
                        )),
                    },
                    "repair" | "repair_hint" => match &value.node {
                        Expr::Str(s) => repair_hint = Some(s.clone()),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `{key}` must be a string"),
                        )),
                    },
                    "strategy" => match &value.node {
                        Expr::Str(_) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `strategy` must be a string"),
                        )),
                    },
                    "target" => match &value.node {
                        Expr::Str(s) if !s.trim().is_empty() => target_filter = Some(s.clone()),
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `target` must be a non-empty string"
                            ),
                        )),
                    },
                    "enabled" => match value.node {
                        Expr::Bool(b) => enabled = b,
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `enabled` must be a boolean"),
                        )),
                    },
                    "require_verify" | "forbid_missing_verify" => match value.node {
                        Expr::Bool(true) => rules.push(DeclarativeRule::RequireVerify),
                        Expr::Bool(false) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `{key}` must be a boolean"),
                        )),
                    },
                    "require_replay_guard" => match value.node {
                        Expr::Bool(true) => rules.push(DeclarativeRule::RequireReplayGuard),
                        Expr::Bool(false) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `require_replay_guard` must be a boolean"
                            ),
                        )),
                    },
                    "forbid_admit" => match value.node {
                        Expr::Bool(true) => rules.push(DeclarativeRule::ForbidAdmit),
                        Expr::Bool(false) => {}
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `forbid_admit` must be a boolean"
                            ),
                        )),
                    },
                    "min_secparam" => match value.node {
                        Expr::Int(n) if n >= 0 => {
                            rules.push(DeclarativeRule::MinSecParam { min: n, strict: false })
                        }
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: key `min_secparam` must be a non-negative integer"
                            ),
                        )),
                    },
                    "forbid" | "disallow" | "pattern" | "match_pattern" | "disallowed_mode" => {
                        if let Err(msg) = extract_string_list_strict(&value.node, &mut forbid_patterns) {
                            errors.push(schema_error(
                                stmt.span,
                                format!("{kind_label} `{name}`: key `{key}` {msg}"),
                            ));
                        }
                    }
                    "match_rule" | "rule" => match &value.node {
                        Expr::Str(r) => match r.to_ascii_lowercase().as_str() {
                            "missing_verify" => rules.push(DeclarativeRule::RequireVerify),
                            "missing_replay_guard" => {
                                rules.push(DeclarativeRule::RequireReplayGuard)
                            }
                            "admit" => rules.push(DeclarativeRule::ForbidAdmit),
                            other => forbid_patterns.push(other.to_string()),
                        },
                        _ => errors.push(schema_error(
                            stmt.span,
                            format!("{kind_label} `{name}`: key `{key}` must be a string"),
                        )),
                    },
                    _ => {
                        errors.push(schema_error(
                            stmt.span,
                            format!(
                                "{kind_label} `{name}`: unknown schema key `{key}`"
                            ),
                        ));
                    }
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Expr(cond) => {
                if !parse_declarative_cond(&cond.node, &mut rules, &mut forbid_patterns) {
                    errors.push(schema_error(
                        stmt.span,
                        format!(
                            "{kind_label} `{name}`: unsupported statement in plugin body"
                        ),
                    ));
                }
            }
            _ => {
                errors.push(schema_error(
                    stmt.span,
                    format!(
                        "{kind_label} `{name}`: unsupported statement in plugin body"
                    ),
                ));
            }
        }
    }

    if is_builtin_strategy_id(&id) {
        errors.push(schema_error(
            decl_span,
            format!(
                "{kind_label} `{name}` cannot override built-in strategy id `{id}`"
            ),
        ));
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    if !forbid_patterns.is_empty() {
        rules.push(DeclarativeRule::ForbidPatterns(forbid_patterns));
    }

    Ok(OvenDeclarativeStrategy {
        id,
        pillar,
        description,
        code,
        severity,
        custom_message,
        repair_hint,
        target_filter,
        enabled,
        rules,
    })
}

fn extract_string_list_strict(expr: &Expr, out: &mut Vec<String>) -> Result<(), &'static str> {
    match expr {
        Expr::Str(s) => {
            out.push(s.clone());
            Ok(())
        }
        Expr::List(es) | Expr::Tuple(es) | Expr::Set(es) => {
            for e in es {
                match &e.node {
                    Expr::Str(s) => out.push(s.clone()),
                    _ => return Err("must be a string or list of strings"),
                }
            }
            Ok(())
        }
        _ => Err("must be a string or list of strings"),
    }
}

fn parse_declarative_cond(
    expr: &Expr,
    rules: &mut Vec<DeclarativeRule>,
    forbid_patterns: &mut Vec<String>,
) -> bool {
    match expr {
        Expr::Binary {
            op,
            lhs,
            rhs,
        } if matches!(op, BinOp::Ge | BinOp::Gt) => {
            if let (Expr::Ident(id), Expr::Int(n)) = (&lhs.node, &rhs.node)
                && (id.eq_ignore_ascii_case("secparam") || id.eq_ignore_ascii_case("lambda"))
                && *n >= 0
            {
                let strict = matches!(op, BinOp::Gt);
                rules.push(DeclarativeRule::MinSecParam { min: *n, strict });
                return true;
            }
            false
        }
        Expr::Ident(id) if id.eq_ignore_ascii_case("has_verify") => {
            rules.push(DeclarativeRule::RequireVerify);
            true
        }
        Expr::Ident(id) if id.eq_ignore_ascii_case("has_replay_guard") => {
            rules.push(DeclarativeRule::RequireReplayGuard);
            true
        }
        Expr::Call { callee, args, .. } => {
            let cname = match &callee.node {
                Expr::Ident(s) => s.to_ascii_lowercase(),
                _ => String::new(),
            };
            if matches!(cname.as_str(), "forbid" | "disallow" | "flag_pattern") {
                for a in args {
                    if extract_string_list_strict(&a.value.node, forbid_patterns).is_err() {
                        return false;
                    }
                }
                !args.is_empty()
            } else if cname == "require_verify" {
                rules.push(DeclarativeRule::RequireVerify);
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

