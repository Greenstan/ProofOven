pub(super) struct SourceMutantCandidate {
    pub(super) id: &'static str,
    pub(super) target: &'static str,
    pub(super) description: &'static str,
    pub(super) mutated_source: String,
}

pub(super) fn generate_source_mutants(source: &str) -> Vec<SourceMutantCandidate> {
    let mut out = Vec::new();

    // SRC-MUT-01: Drop encryption mask (`* pk ^ r` / `* (pk ^ r)` -> nothing)
    {
        let mutated = if source.contains(" * (pk ^ r)") {
            Some(source.replacen(" * (pk ^ r)", "", 1))
        } else if source.contains(" * pk ^ r") {
            Some(source.replacen(" * pk ^ r", "", 1))
        } else if source.contains("* pk ^ r") {
            Some(source.replacen("* pk ^ r", "", 1))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-01",
                target: "encrypt",
                description: "Drop encryption mask (`* pk ^ r` removed in `encrypt`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-02: Leak `sk` in `keygen` (`(G.g ^ sk, sk)` -> `((G.g ^ sk, sk), sk)`)
    {
        if source.contains("(G.g ^ sk, sk)") {
            let m = source.replacen("(G.g ^ sk, sk)", "((G.g ^ sk, sk), sk)", 1);
            if m != source {
                out.push(SourceMutantCandidate {
                    id: "SRC-MUT-02",
                    target: "keygen",
                    description: "Leak secret key `sk` inside public key returned by `keygen`",
                    mutated_source: m,
                });
            }
        }
    }

    // SRC-MUT-03: Reduction drops message `m` (`(if b then m1 else m0) * Z` -> `Z`)
    {
        let mutated = if source.contains("(if b then m1 else m0) * Z") {
            Some(source.replacen("(if b then m1 else m0) * Z", "Z", 1))
        } else if source.contains("Z * (if b then m1 else m0)") {
            Some(source.replacen("Z * (if b then m1 else m0)", "Z", 1))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-03",
                target: "reduction",
                description: "Reduction drops challenge message `m` (forwards bare `Z` to `A.guess`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-04: Replace group `*` with `+` in `encrypt` (`m * pk ^ r` -> `m + pk ^ r`)
    {
        let mutated = if source.contains("m * (pk ^ r)") {
            Some(source.replacen("m * (pk ^ r)", "m + (pk ^ r)", 1))
        } else if source.contains("m * pk ^ r") {
            Some(source.replacen("m * pk ^ r", "m + pk ^ r", 1))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-04",
                target: "encrypt",
                description: "Replace group multiplication `*` with `+` in `encrypt`",
                mutated_source: m,
            });
        }
    }

    let is_hybrid_functor = source.contains(": KEM") && source.contains(": SymEnc");

    // SRC-MUT-05: Duplicate adversary `A.guess` call in `reduction` (Slice 1)
    if !is_hybrid_functor {
        let lines: Vec<&str> = source.lines().collect();
        let red_start = lines
            .iter()
            .position(|l| l.trim_start().starts_with("reduction "))
            .unwrap_or(0);
        if let Some(rel_idx) = lines[red_start..]
            .iter()
            .position(|l| l.contains(".guess("))
        {
            let guess_idx = red_start + rel_idx;
            let guess_line = lines[guess_idx];
            let indent_len = guess_line.len() - guess_line.trim_start().len();
            let indent = &guess_line[..indent_len];
            let trimmed = guess_line.trim_start();
            if let Some((lhs_raw, rhs)) = trimmed.split_once("<-") {
                let lhs = lhs_raw.trim();
                let dup_var = format!("{lhs}_dup");
                let dup_line = format!("{indent}{dup_var} <-{}", rhs);
                let mut new_lines: Vec<String> = Vec::with_capacity(lines.len() + 1);
                for (i, l) in lines.iter().enumerate() {
                    if i == guess_idx {
                        new_lines.push((*l).to_string());
                        new_lines.push(dup_line.clone());
                    } else if i == guess_idx + 1 && l.trim_start().starts_with("return ") {
                        new_lines.push(l.replacen(lhs, &dup_var, 1));
                    } else {
                        new_lines.push((*l).to_string());
                    }
                }
                let mut m = new_lines.join("\n");
                if source.ends_with('\n') {
                    m.push('\n');
                }
                if m != source {
                    out.push(SourceMutantCandidate {
                        id: "SRC-MUT-05",
                        target: "reduction",
                        description: "Duplicate adversary `A.guess` call inside `reduction`",
                        mutated_source: m,
                    });
                }
            }
        }
    }

    // SRC-MUT-06: Swap `A.choose` and `A.guess` order in `reduction` (Slice 1)
    if !is_hybrid_functor {
        let lines: Vec<&str> = source.lines().collect();
        let red_start = lines
            .iter()
            .position(|l| l.trim_start().starts_with("reduction "))
            .unwrap_or(0);
        let choose_idx = lines[red_start..]
            .iter()
            .position(|l| l.contains(".choose("))
            .map(|i| red_start + i);
        let guess_idx = lines[red_start..]
            .iter()
            .position(|l| l.contains(".guess("))
            .map(|i| red_start + i);
        if let (Some(ci), Some(gi)) = (choose_idx, guess_idx)
            && ci < gi
        {
            let mut new_lines: Vec<String> = lines.iter().map(|s| (*s).to_string()).collect();
            let choose_line = new_lines[ci].clone();
            let guess_line = new_lines[gi].clone();
            // Prefer well-scoped swap when `b <-$ Bool` sits between choose and guess so the
            // mutant reaches CoreV3 ordering verification rather than stopping at name lookup.
            if gi == ci + 2 && new_lines[ci + 1].trim() == "b <-$ Bool" {
                let scoped_guess = guess_line.replace("(if b then m1 else m0) * Z", "Z");
                let coin_line = new_lines[ci + 1].clone();
                new_lines[ci] = coin_line;
                new_lines[ci + 1] = scoped_guess;
                new_lines[gi] = choose_line;
            } else {
                new_lines[ci] = guess_line;
                new_lines[gi] = choose_line;
            }
            let mut m = new_lines.join("\n");
            if source.ends_with('\n') {
                m.push('\n');
            }
            if m != source {
                out.push(SourceMutantCandidate {
                    id: "SRC-MUT-06",
                    target: "reduction",
                    description: "Swap `A.choose` and `A.guess` call order inside `reduction`",
                    mutated_source: m,
                });
            }
        }
    }

    // ------------------------------------------------------------------------
    // Slice 2 (`EUF_CMA` / `MAC`) source mutation operators
    // ------------------------------------------------------------------------

    // SRC-MUT-MAC-01: Constant MAC tag (`return F(k, m)` -> `return 0`)
    if source.contains("return F(k, m)") {
        let m = source.replacen("return F(k, m)", "return 0", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-01",
                target: "tag",
                description: "Replace PRF-MAC tag with constant 0 (`return 0`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-MAC-02: Leak MAC secret key in tag (`return F(k, m)` -> `return (F(k, m), k)`)
    if source.contains("return F(k, m)") {
        let m = source.replacen("return F(k, m)", "return (F(k, m), k)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-02",
                target: "tag",
                description: "Leak secret key `k` alongside MAC tag (`return (F(k, m), k)`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-MAC-03: Drop fresh-message guard (`and not (m in Q)` removed in reduction)
    if source.contains(" and not (m in Q)") {
        let m = source.replacen(" and not (m in Q)", "", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-03",
                target: "reduction",
                description: "Drop EUF-CMA fresh-message guard (`and not (m in Q)` removed)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-MAC-04: Understated guessing bound (`q_V / 2^128` -> `1 / 2^128`)
    if source.contains("q_V / 2^128") {
        let m = source.replace("q_V / 2^128", "1 / 2^128");
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-MAC-04",
                target: "bound",
                description: "Understate EUF-CMA guessing bound (`q_V / 2^128` -> `1 / 2^128`)",
                mutated_source: m,
            });
        }
    }

    // ------------------------------------------------------------------------
    // Slice 3 (`realizes` / `simulator`) source mutation operators
    // ------------------------------------------------------------------------

    // SRC-MUT-SIM-01: OTP pad removal (`(msg + pad) % 257` -> `msg`)
    if source.contains("(msg + pad) % 257") {
        let m = source.replacen("(msg + pad) % 257", "msg", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-01",
                target: "protocol",
                description: "Remove OTP uniform pad mask (`(msg + pad) % 257` -> `msg`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-SIM-02: Shamir drop mask (`(secret + r * 2) % 17` -> `secret`)
    if source.contains("(secret + r * 2) % 17") {
        let m = source.replacen("(secret + r * 2) % 17", "secret", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-02",
                target: "protocol",
                description: "Drop Shamir random mask on share 2 (`(secret + r * 2) % 17` -> `secret`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-SIM-03: Drop a `case corrupt(...)` branch from simulation proof
    if source.contains("case corrupt(") {
        let lines: Vec<&str> = source.lines().collect();
        if let Some(last_case_idx) = lines
            .iter()
            .rposition(|l| l.trim_start().starts_with("case corrupt("))
        {
            let case_indent =
                lines[last_case_idx].len() - lines[last_case_idx].trim_start().len();
            let mut end_idx = last_case_idx + 1;
            while end_idx < lines.len() {
                let trimmed = lines[end_idx].trim();
                if trimmed.is_empty() {
                    end_idx += 1;
                    continue;
                }
                let ind = lines[end_idx].len() - lines[end_idx].trim_start().len();
                if ind > case_indent {
                    end_idx += 1;
                } else {
                    break;
                }
            }
            let mut new_lines: Vec<&str> = Vec::with_capacity(lines.len());
            for (i, l) in lines.iter().enumerate() {
                if i < last_case_idx || i >= end_idx {
                    new_lines.push(*l);
                }
            }
            let mut m = new_lines.join("\n");
            if source.ends_with('\n') {
                m.push('\n');
            }
            if m != source {
                out.push(SourceMutantCandidate {
                    id: "SRC-MUT-SIM-03",
                    target: "proof",
                    description: "Drop a `case corrupt(...)` branch from simulation proof",
                    mutated_source: m,
                });
            }
        }
    }

    // SRC-MUT-SIM-04: Simulator reads honest input (`sim_ct` -> `msg` or `sim_share` -> `secret`)
    if source.contains("simulator ") {
        let mutated = if source.contains("output (msg_len, sim_ct)") {
            Some(source.replacen("output (msg_len, sim_ct)", "output (msg_len, msg)", 1))
        } else if source.contains("output (share_len, sim_share)") {
            Some(source.replacen(
                "output (share_len, sim_share)",
                "output (share_len, secret)",
                1,
            ))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-04",
                target: "simulator",
                description: "Simulator reads honest secret input directly (breaks isolation)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-SIM-05: Simulator reads undeclared leakage (`msg_len`/`share_len` -> `undeclared_leak`)
    if source.contains("simulator ") {
        let mutated = if source.contains("output (msg_len, sim_ct)") {
            Some(source.replacen(
                "output (msg_len, sim_ct)",
                "output (undeclared_leak, sim_ct)",
                1,
            ))
        } else if source.contains("output (share_len, sim_share)") {
            Some(source.replacen(
                "output (share_len, sim_share)",
                "output (undeclared_leak, sim_share)",
                1,
            ))
        } else {
            None
        };
        if let Some(m) = mutated
            && m != source
        {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-SIM-05",
                target: "simulator",
                description: "Simulator references undeclared leakage symbol (`undeclared_leak`)",
                mutated_source: m,
            });
        }
    }

    // ------------------------------------------------------------------------
    // Slice 4 (`HybridPKE` functor) source mutation operators
    // ------------------------------------------------------------------------

    // SRC-MUT-HYB-01: Constant DEM key (`D.encrypt(ss, m)` -> `D.encrypt(0, m)`)
    if source.contains("D.encrypt(ss, m)") {
        let m = source.replacen("D.encrypt(ss, m)", "D.encrypt(0, m)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-01",
                target: "encrypt",
                description: "Replace KEM shared secret with constant DEM key (`D.encrypt(0, m)`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-HYB-02: Plaintext in clear (`return (c_kem, c_dem)` -> `return (c_kem, m)`)
    if source.contains("return (c_kem, c_dem)") {
        let m = source.replacen("return (c_kem, c_dem)", "return (c_kem, m)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-02",
                target: "encrypt",
                description: "Return plaintext in clear (`return (c_kem, m)`)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-HYB-03: Drop KEM assumption (`assuming IND_CPA(K), OT_IND(D)` -> `assuming OT_IND(D)`)
    if source.contains("assuming IND_CPA(K), OT_IND(D)") {
        let m = source.replacen("assuming IND_CPA(K), OT_IND(D)", "assuming OT_IND(D)", 1);
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-03",
                target: "assumptions",
                description: "Drop KEM security assumption (`assuming IND_CPA(K)` removed)",
                mutated_source: m,
            });
        }
    }

    // SRC-MUT-HYB-04: Drop DEM term in bound (`Adv(IND_CPA(K)) + Adv(OT_IND(D))` -> `Adv(IND_CPA(K))`)
    if source.contains("Adv(IND_CPA(K)) + Adv(OT_IND(D))") {
        let m = source.replacen(
            "Adv(IND_CPA(K)) + Adv(OT_IND(D))",
            "Adv(IND_CPA(K))",
            1,
        );
        if m != source {
            out.push(SourceMutantCandidate {
                id: "SRC-MUT-HYB-04",
                target: "bound",
                description: "Drop DEM advantage term from hybrid security bound",
                mutated_source: m,
            });
        }
    }

    out
}
