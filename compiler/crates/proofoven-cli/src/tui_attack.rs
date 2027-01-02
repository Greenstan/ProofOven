use crossterm::event::{self, Event, KeyCode, KeyEventKind, KeyModifiers};
use crossterm::execute;
use crossterm::terminal::{
    disable_raw_mode, enable_raw_mode, EnterAlternateScreen, LeaveAlternateScreen,
};
use proofoven_cryptanalysis::plugin_registry::{PluginAuditReport, PluginFinding};
use proofoven_cryptanalysis::symmetric_trails::{ActiveSBoxBoundCert, SBoxReport};
use proofoven_cryptanalysis::witness::{ATTACK_FOUND_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL};
use proofoven_cryptanalysis::{AnalysisReport, EpistemicHorizonReceipt};
use ratatui::backend::CrosstermBackend;
use ratatui::layout::{Constraint, Direction, Layout};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, List, ListItem, ListState, Paragraph, Wrap};
use ratatui::{Frame, Terminal};
use std::io::{self, IsTerminal, Stdout};
use std::time::Duration;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttackFocusPane {
    Findings,
    Heatmap,
    WitnessDetail,
}

impl AttackFocusPane {
    pub fn label(self) -> &'static str {
        match self {
            AttackFocusPane::Findings => "Findings",
            AttackFocusPane::Heatmap => "Heatmap",
            AttackFocusPane::WitnessDetail => "Witness & Horizon",
        }
    }

    pub fn next(self) -> Self {
        match self {
            AttackFocusPane::Findings => AttackFocusPane::Heatmap,
            AttackFocusPane::Heatmap => AttackFocusPane::WitnessDetail,
            AttackFocusPane::WitnessDetail => AttackFocusPane::Findings,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttackFindingItem {
    pub code: String,
    pub severity: String,
    pub pillar: String,
    pub strategy_id: String,
    pub target: String,
    pub message: String,
    pub witness: Option<String>,
    pub trace_steps: Vec<String>,
    pub repair_hint: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeatmapView {
    SymmetricTrail {
        cipher: String,
        rounds: usize,
        min_active_sboxes: usize,
        branch_number: usize,
        sbox_name: String,
        max_ddt: u32,
        max_lat: i32,
        max_bct: u32,
        grid: Vec<Vec<bool>>,
    },
    ZkCircuitMatrix {
        circuit_name: String,
        rows: Vec<(String, bool, String)>,
    },
    ProtocolMatrix {
        rows: Vec<(String, bool)>,
    },
}

pub struct AttackTuiApp {
    pub target: String,
    pub pillar: String,
    pub findings: Vec<AttackFindingItem>,
    pub selected_finding: usize,
    pub focus: AttackFocusPane,
    pub show_horizon: bool,
    pub detail_scroll: u16,
    pub heatmap: HeatmapView,
    pub horizon: EpistemicHorizonReceipt,
    pub verdict_override: Option<String>,
    pub should_quit: bool,
}

fn parse_heatmap_grid(raw: &str) -> Vec<Vec<bool>> {
    let mut grid = Vec::new();
    for line in raw.lines() {
        let cells: Vec<bool> = line
            .chars()
            .filter_map(|c| match c {
                '#' => Some(true),
                '.' => Some(false),
                _ => None,
            })
            .collect();
        if !cells.is_empty() {
            grid.push(cells);
        }
    }
    // R4-UI-04: never fabricate a default AES 4-round grid when no real grid was emitted.
    grid
}

fn merge_horizons(
    has_findings: bool,
    report: Option<&AnalysisReport>,
    plugin_report: Option<&PluginAuditReport>,
) -> EpistemicHorizonReceipt {
    let mut searched = Vec::new();
    let mut unmodeled = Vec::new();
    let mut bounds_parts = Vec::new();

    if let Some(r) = report {
        for s in &r.horizon.searched_attacks {
            if !searched.contains(s) {
                searched.push(s.clone());
            }
        }
        for u in &r.horizon.unmodeled_classes {
            if !unmodeled.contains(u) {
                unmodeled.push(u.clone());
            }
        }
        if !r.horizon.horizon_bounds.is_empty() {
            bounds_parts.push(r.horizon.horizon_bounds.clone());
        }
    }

    if let Some(pr) = plugin_report {
        for s in &pr.epistemic_horizon.searched_attacks {
            if !searched.contains(s) {
                searched.push(s.clone());
            }
        }
        for u in &pr.epistemic_horizon.unmodeled_classes {
            if !unmodeled.contains(u) {
                unmodeled.push(u.clone());
            }
        }
        if !pr.epistemic_horizon.horizon_bounds.is_empty()
            && !bounds_parts.contains(&pr.epistemic_horizon.horizon_bounds)
        {
            bounds_parts.push(pr.epistemic_horizon.horizon_bounds.clone());
        }
    }

    // R4-UI-04: never fabricate a "Wide Trail active S-box" claim when no checks ran.
    if unmodeled.is_empty() {
        unmodeled.push("Physical side-channels (timing, power, EM, fault injection)".to_string());
        unmodeled.push("Unmodeled algebraic/structural attacks outside the declared horizon".to_string());
    }
    let horizon_bounds = if bounds_parts.is_empty() {
        "No bounded check horizon reported by active pillar(s)".to_string()
    } else {
        bounds_parts.join(" | ")
    };

    EpistemicHorizonReceipt {
        verdict_label: if has_findings {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else if searched.is_empty() {
            "NO CHECKS RECORDED IN TUI VIEW".to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        },
        searched_attacks: searched,
        horizon_bounds,
        unmodeled_classes: unmodeled,
    }
}

fn build_zk_heatmap(findings: &[AttackFindingItem]) -> HeatmapView {
    let circuit_name = findings
        .iter()
        .find(|f| f.pillar.eq_ignore_ascii_case("zk"))
        .map(|f| f.target.clone())
        .unwrap_or_else(|| "(none analyzed)".to_string());

    // R4-UI-04: display only real findings; never fabricate passing `■ OK` baseline rows.
    let rows: Vec<(String, bool, String)> = findings
        .iter()
        .filter(|f| f.pillar.eq_ignore_ascii_case("zk"))
        .map(|f| {
            (
                format!("{} ({})", f.code, f.target),
                false,
                f.witness.clone().unwrap_or_else(|| f.message.clone()),
            )
        })
        .collect();

    HeatmapView::ZkCircuitMatrix { circuit_name, rows }
}

impl AttackTuiApp {
    pub fn from_attack_outputs(
        target: impl Into<String>,
        pillar: impl Into<String>,
        report: Option<&AnalysisReport>,
        plugin_report: Option<&PluginAuditReport>,
        sym: Option<(&SBoxReport, &ActiveSBoxBoundCert)>,
    ) -> Self {
        let target_str = target.into();
        let pillar_str = pillar.into();
        let mut findings: Vec<AttackFindingItem> = Vec::new();

        if let Some(r) = report {
            for w in &r.witnesses {
                let mut witness_parts = Vec::new();
                if let Some(ref sec) = w.recovered_secret {
                    witness_parts.push(format!("recovered_secret={sec}"));
                }
                if let Some(adv) = w.observed_advantage {
                    if let Some(bound) = w.claimed_bound {
                        witness_parts.push(format!("adv={adv:.4} > claimed_bound={bound:.4}"));
                    } else {
                        witness_parts.push(format!("adv={adv:.4}"));
                    }
                }
                if let Some(ref hop) = w.diagnostic.failing_hop {
                    witness_parts.push(format!("failing_hop={hop}"));
                }
                let witness_str = if witness_parts.is_empty() {
                    Some(w.summary.clone())
                } else {
                    Some(witness_parts.join(" · "))
                };
                let repair = if w.repair_recipe.is_empty() {
                    None
                } else {
                    Some(w.repair_recipe.join(" | "))
                };
                findings.push(AttackFindingItem {
                    code: w.diagnostic.code.clone(),
                    severity: "error".to_string(),
                    pillar: if w.attack_id.contains("ECB")
                        || w.attack_id.contains("CBC")
                        || w.attack_id.contains("RC4")
                        || w.attack_id.contains("DES")
                        || w.attack_id.contains("19")
                        || w.attack_id.contains("20")
                    {
                        "sym".to_string()
                    } else {
                        "proto".to_string()
                    },
                    strategy_id: w.attack_id.clone(),
                    target: w.target_name.clone(),
                    message: w.summary.clone(),
                    witness: witness_str,
                    trace_steps: w.trace_steps.clone(),
                    repair_hint: repair,
                });
            }
        }

        if let Some(pr) = plugin_report {
            for pf in &pr.findings {
                Self::push_plugin_finding(&mut findings, pf);
            }
        }

        let horizon = merge_horizons(!findings.is_empty(), report, plugin_report);

        let pillar_lower = pillar_str.to_ascii_lowercase();
        let has_zk = pillar_lower == "zk"
            || findings
                .iter()
                .any(|f| f.pillar.eq_ignore_ascii_case("zk"));

        let heatmap = if let Some((sbox, cert)) = sym {
            if has_zk && pillar_lower == "zk" {
                build_zk_heatmap(&findings)
            } else {
                HeatmapView::SymmetricTrail {
                    cipher: cert.cipher.clone(),
                    rounds: cert.rounds,
                    min_active_sboxes: cert.min_active_sboxes,
                    branch_number: cert.branch_number,
                    sbox_name: sbox.name.clone(),
                    max_ddt: sbox.max_ddt,
                    max_lat: sbox.max_lat,
                    max_bct: sbox.max_bct,
                    grid: parse_heatmap_grid(&cert.heatmap),
                }
            }
        } else if has_zk {
            build_zk_heatmap(&findings)
        } else {
            let mut rows = Vec::new();
            for cls in &horizon.searched_attacks {
                let cls_lower = cls.to_ascii_lowercase();
                let hit = findings.iter().any(|f| {
                    cls_lower.contains(&f.strategy_id.to_ascii_lowercase())
                        || cls_lower.contains(&f.code.to_ascii_lowercase())
                        || f.message.to_ascii_lowercase().contains(&cls_lower)
                });
                rows.push((cls.clone(), hit));
            }
            HeatmapView::ProtocolMatrix { rows }
        };

        Self {
            target: target_str,
            pillar: pillar_str,
            findings,
            selected_finding: 0,
            focus: AttackFocusPane::Findings,
            show_horizon: true,
            detail_scroll: 0,
            heatmap,
            horizon,
            verdict_override: None,
            should_quit: false,
        }
    }

    /// Attach additional findings from non-L1 pillars (`equiv`, `ac4`, `concrete`, `bv`, `nt`).
    pub fn with_extra_findings(mut self, extra: Vec<AttackFindingItem>) -> Self {
        for item in extra {
            let exists = self.findings.iter().any(|f| {
                f.code == item.code
                    && f.target == item.target
                    && f.strategy_id == item.strategy_id
            });
            if !exists {
                self.findings.push(item);
            }
        }
        if !self.findings.is_empty() {
            self.horizon.verdict_label = ATTACK_FOUND_VERDICT_LABEL.to_string();
        }
        self
    }

    /// Override the displayed status badge with the actual attack outcome verdict
    /// (ensuring the TUI never prints `NO ATTACK FOUND` on a `BURNT` exit code).
    pub fn with_verdict_override(mut self, label: impl Into<String>) -> Self {
        let lbl = label.into();
        self.horizon.verdict_label = lbl.clone();
        self.verdict_override = Some(lbl);
        self
    }

    fn push_plugin_finding(findings: &mut Vec<AttackFindingItem>, pf: &PluginFinding) {
        let already_exists = findings
            .iter()
            .any(|f| f.code == pf.code && f.target == pf.target && f.strategy_id == pf.strategy_id);
        if !already_exists {
            findings.push(AttackFindingItem {
                code: pf.code.clone(),
                severity: pf.severity.clone(),
                pillar: pf.pillar.clone(),
                strategy_id: pf.strategy_id.clone(),
                target: pf.target.clone(),
                message: pf.message.clone(),
                witness: pf.witness.clone(),
                trace_steps: Vec::new(),
                repair_hint: pf.repair_hint.clone(),
            });
        }
    }

    pub fn selected(&self) -> Option<&AttackFindingItem> {
        self.findings.get(self.selected_finding)
    }

    pub fn status_badge(&self) -> &str {
        if let Some(ref lbl) = self.verdict_override {
            return lbl.as_str();
        }
        if !self.findings.is_empty() {
            "ATTACK FOUND"
        } else if self.horizon.searched_attacks.is_empty() {
            "NO CHECKS RECORDED"
        } else {
            "NO ATTACK FOUND"
        }
    }

    /// Process a keypress event. Returns `true` when the TUI should quit.
    pub fn handle_key(&mut self, code: KeyCode) -> bool {
        match code {
            KeyCode::Char('q') | KeyCode::Esc => {
                self.should_quit = true;
                true
            }
            KeyCode::Down | KeyCode::Char('j') => {
                if self.focus == AttackFocusPane::WitnessDetail {
                    self.detail_scroll = self.detail_scroll.saturating_add(1);
                } else if !self.findings.is_empty() {
                    self.selected_finding =
                        (self.selected_finding + 1).min(self.findings.len() - 1);
                    self.detail_scroll = 0;
                }
                false
            }
            KeyCode::Up | KeyCode::Char('k') => {
                if self.focus == AttackFocusPane::WitnessDetail {
                    self.detail_scroll = self.detail_scroll.saturating_sub(1);
                } else {
                    self.selected_finding = self.selected_finding.saturating_sub(1);
                    self.detail_scroll = 0;
                }
                false
            }
            KeyCode::Home | KeyCode::Char('g') => {
                self.selected_finding = 0;
                self.detail_scroll = 0;
                false
            }
            KeyCode::End | KeyCode::Char('G') => {
                if !self.findings.is_empty() {
                    self.selected_finding = self.findings.len() - 1;
                    self.detail_scroll = 0;
                }
                false
            }
            KeyCode::Tab => {
                self.focus = self.focus.next();
                false
            }
            KeyCode::Char('h') => {
                self.show_horizon = !self.show_horizon;
                false
            }
            _ => false,
        }
    }

    pub fn render(&self, frame: &mut Frame) {
        let outer = Layout::default()
            .direction(Direction::Vertical)
            .constraints([
                Constraint::Length(3),
                Constraint::Min(10),
                Constraint::Length(3),
            ])
            .split(frame.area());

        // 1. Header bar
        let badge = self.status_badge();
        let is_clean = self.findings.is_empty()
            && !self.horizon.searched_attacks.is_empty()
            && self.verdict_override.is_none();
        let is_attack = !self.findings.is_empty()
            || self
                .verdict_override
                .as_deref()
                .is_some_and(|v| v.contains("ATTACK") || v.contains("BURNT"));
        let badge_style = if is_attack {
            Style::default()
                .fg(Color::White)
                .bg(Color::Rgb(220, 38, 38))
                .add_modifier(Modifier::BOLD)
        } else if is_clean {
            Style::default()
                .fg(Color::Black)
                .bg(Color::Rgb(52, 211, 153))
                .add_modifier(Modifier::BOLD)
        } else {
            Style::default()
                .fg(Color::Black)
                .bg(Color::Rgb(245, 194, 66))
                .add_modifier(Modifier::BOLD)
        };
        let header_line = Line::from(vec![
            Span::styled(
                "ProofOven Attack Explorer",
                Style::default()
                    .fg(Color::Rgb(245, 180, 65))
                    .add_modifier(Modifier::BOLD),
            ),
            Span::raw("  ·  "),
            Span::styled(&self.target, Style::default().fg(Color::White)),
            Span::raw("  ·  pillar: "),
            Span::styled(&self.pillar, Style::default().fg(Color::Cyan)),
            Span::raw(format!("  ·  findings: {}  ·  ", self.findings.len())),
            Span::styled(format!(" {badge} "), badge_style),
        ]);
        let header = Paragraph::new(header_line).block(
            Block::default()
                .borders(Borders::ALL)
                .border_style(Style::default().fg(Color::Rgb(245, 180, 65))),
        );
        frame.render_widget(header, outer[0]);

        // 2. Main body: Left Findings | Right (Top Heatmap / Bottom Witness & Horizon)
        let columns = Layout::default()
            .direction(Direction::Horizontal)
            .constraints([Constraint::Percentage(42), Constraint::Percentage(58)])
            .split(outer[1]);

        let right_panes = Layout::default()
            .direction(Direction::Vertical)
            .constraints([Constraint::Percentage(34), Constraint::Percentage(66)])
            .split(columns[1]);

        let focus_style = |pane: AttackFocusPane| -> Style {
            if self.focus == pane {
                Style::default().fg(Color::Rgb(245, 180, 65))
            } else {
                Style::default().fg(Color::DarkGray)
            }
        };

        // Left pane: scrollable Findings list
        let items: Vec<ListItem> = if self.findings.is_empty() {
            let (msg, color) = if is_attack {
                (
                    "▲ Attack reported by active pillar(s) — see CLI output for details",
                    Color::Rgb(248, 113, 113),
                )
            } else if self.horizon.searched_attacks.is_empty() {
                (
                    "○ No checks recorded in this TUI view (run without --tui for full pillar output)",
                    Color::Rgb(245, 194, 66),
                )
            } else {
                (
                    "✓ No attacks found within modeled horizon",
                    Color::Rgb(52, 211, 153),
                )
            };
            vec![ListItem::new(Line::from(Span::styled(
                msg,
                Style::default().fg(color),
            )))]
        } else {
            self.findings
                .iter()
                .enumerate()
                .map(|(idx, f)| {
                    let marker = if idx == self.selected_finding {
                        "▶ "
                    } else {
                        "  "
                    };
                    let sev = if f.severity.eq_ignore_ascii_case("error") {
                        "ERR"
                    } else if f.severity.eq_ignore_ascii_case("warning") {
                        "WRN"
                    } else {
                        "INF"
                    };
                    let text = format!(
                        "{marker}[{sev}] {} ({}/{}) → {}",
                        f.code, f.pillar, f.strategy_id, f.target
                    );
                    let style = if idx == self.selected_finding {
                        Style::default()
                            .fg(Color::Black)
                            .bg(Color::Rgb(245, 180, 65))
                            .add_modifier(Modifier::BOLD)
                    } else if f.severity.eq_ignore_ascii_case("error") {
                        Style::default().fg(Color::Rgb(248, 113, 113))
                    } else {
                        Style::default().fg(Color::Rgb(251, 191, 36))
                    };
                    ListItem::new(text).style(style)
                })
                .collect()
        };
        let list = List::new(items).block(
            Block::default()
                .title(format!(" Findings ({}) ", self.findings.len()))
                .borders(Borders::ALL)
                .border_style(focus_style(AttackFocusPane::Findings)),
        );
        let mut list_state = ListState::default();
        if !self.findings.is_empty() {
            list_state.select(Some(self.selected_finding));
        }
        frame.render_stateful_widget(list, columns[0], &mut list_state);

        // Right top pane: Heatmap / Constraint Matrix
        let (heatmap_title, heatmap_lines) = self.build_heatmap_lines();
        let heatmap_widget = Paragraph::new(heatmap_lines)
            .wrap(Wrap { trim: false })
            .block(
                Block::default()
                    .title(heatmap_title)
                    .borders(Borders::ALL)
                    .border_style(focus_style(AttackFocusPane::Heatmap)),
            );
        frame.render_widget(heatmap_widget, right_panes[0]);

        // Right bottom pane: Selected finding witness + repair + Epistemic Horizon Receipt
        let detail_lines = self.build_detail_lines();
        let detail_title = format!(
            " Witness, Repair & Epistemic Horizon (Horizon: {}) ",
            if self.show_horizon { "ON" } else { "HIDDEN" }
        );
        let detail_widget = Paragraph::new(detail_lines)
            .wrap(Wrap { trim: false })
            .scroll((self.detail_scroll, 0))
            .block(
                Block::default()
                    .title(detail_title)
                    .borders(Borders::ALL)
                    .border_style(focus_style(AttackFocusPane::WitnessDetail)),
            );
        frame.render_widget(detail_widget, right_panes[1]);

        // 3. Footer keybindings
        let footer = Paragraph::new(Line::from(vec![
            Span::styled(
                "j/k: navigate · Tab: focus · h: toggle horizon · q: quit",
                Style::default().fg(Color::Gray),
            ),
            Span::raw("   │   "),
            Span::styled(
                format!("Focus: {}", self.focus.label()),
                Style::default().fg(Color::Cyan),
            ),
        ]))
        .block(
            Block::default()
                .borders(Borders::ALL)
                .border_style(Style::default().fg(Color::DarkGray)),
        );
        frame.render_widget(footer, outer[2]);
    }

    fn build_heatmap_lines(&self) -> (String, Vec<Line<'static>>) {
        match &self.heatmap {
            HeatmapView::SymmetricTrail {
                cipher,
                rounds,
                min_active_sboxes,
                branch_number,
                sbox_name,
                max_ddt,
                max_lat,
                max_bct,
                grid,
            } => {
                let mut lines = vec![
                    Line::from(vec![
                        Span::styled(
                            format!("{cipher} ({rounds}R Wide Trail)"),
                            Style::default()
                                .fg(Color::Cyan)
                                .add_modifier(Modifier::BOLD),
                        ),
                        Span::raw(format!(
                            "  min_active={min_active_sboxes}  branch={branch_number}"
                        )),
                    ]),
                    Line::from(format!(
                        "S-Box {sbox_name}: max_DDT={max_ddt} · max_LAT={max_lat} · max_BCT={max_bct}"
                    )),
                    Line::from(vec![
                        Span::styled("Legend: ", Style::default().fg(Color::DarkGray)),
                        Span::styled(
                            "■ active",
                            Style::default()
                                .fg(Color::Rgb(248, 113, 113))
                                .add_modifier(Modifier::BOLD),
                        ),
                        Span::raw("  "),
                        Span::styled("· inactive", Style::default().fg(Color::DarkGray)),
                        Span::raw("  (4×4 state columns)"),
                    ]),
                ];
                if grid.is_empty() {
                    lines.push(Line::from(Span::styled(
                        "(no heatmap grid emitted)",
                        Style::default().fg(Color::DarkGray),
                    )));
                }
                for (r_idx, row) in grid.iter().enumerate() {
                    let active_cnt = row.iter().filter(|&&b| b).count();
                    let mut spans: Vec<Span<'static>> = vec![Span::styled(
                        format!("R{:02} │ ", r_idx + 1),
                        Style::default()
                            .fg(Color::Rgb(245, 180, 65))
                            .add_modifier(Modifier::BOLD),
                    )];
                    for (c_idx, &is_active) in row.iter().enumerate() {
                        if c_idx > 0 && c_idx % 4 == 0 {
                            spans.push(Span::raw(" "));
                        }
                        if is_active {
                            spans.push(Span::styled(
                                "■",
                                Style::default()
                                    .fg(Color::Rgb(239, 68, 68))
                                    .add_modifier(Modifier::BOLD),
                            ));
                        } else {
                            spans.push(Span::styled("·", Style::default().fg(Color::DarkGray)));
                        }
                    }
                    spans.push(Span::styled(
                        format!(" │ active={active_cnt:02}"),
                        Style::default().fg(Color::Gray),
                    ));
                    lines.push(Line::from(spans));
                }
                (
                    " Active S-Box / Differential Trail Heatmap ".to_string(),
                    lines,
                )
            }
            HeatmapView::ZkCircuitMatrix { circuit_name, rows } => {
                let constrained = rows.iter().filter(|(_, ok, _)| *ok).count();
                let unconstrained = rows.len().saturating_sub(constrained);
                let mut lines = vec![
                    Line::from(vec![
                        Span::styled(
                            format!("Circuit `{circuit_name}`"),
                            Style::default()
                                .fg(Color::Cyan)
                                .add_modifier(Modifier::BOLD),
                        ),
                        Span::raw(format!(
                            "  ·  constrained={constrained}  unconstrained={unconstrained}"
                        )),
                    ]),
                    Line::from(vec![
                        Span::styled("Matrix: ", Style::default().fg(Color::DarkGray)),
                        Span::styled(
                            "■ CONSTRAINED",
                            Style::default()
                                .fg(Color::Rgb(52, 211, 153))
                                .add_modifier(Modifier::BOLD),
                        ),
                        Span::raw("  "),
                        Span::styled(
                            "▲ UNCONSTRAINED",
                            Style::default()
                                .fg(Color::Rgb(239, 68, 68))
                                .add_modifier(Modifier::BOLD),
                        ),
                    ]),
                ];
                if rows.is_empty() {
                    lines.push(Line::from(Span::styled(
                        "(no ZK circuits analyzed or no constraint findings emitted)",
                        Style::default().fg(Color::DarkGray),
                    )));
                }
                for (name, is_ok, note) in rows {
                    let (glyph, style) = if *is_ok {
                        (
                            "■ OK  ",
                            Style::default()
                                .fg(Color::Rgb(52, 211, 153))
                                .add_modifier(Modifier::BOLD),
                        )
                    } else {
                        (
                            "▲ LEAK",
                            Style::default()
                                .fg(Color::Rgb(239, 68, 68))
                                .add_modifier(Modifier::BOLD),
                        )
                    };
                    lines.push(Line::from(vec![
                        Span::styled(glyph, style),
                        Span::raw(" │ "),
                        Span::styled(name.clone(), Style::default().fg(Color::White)),
                        Span::raw(format!(" — {note}")),
                    ]));
                }
                (" ZK Circuit Constraint & Witness Matrix ".to_string(), lines)
            }
            HeatmapView::ProtocolMatrix { rows } => {
                let mut lines = vec![Line::from(Span::styled(
                    "Attack-Class Coverage Matrix",
                    Style::default()
                        .fg(Color::Cyan)
                        .add_modifier(Modifier::BOLD),
                ))];
                if rows.is_empty() {
                    lines.push(Line::from(Span::styled(
                        "(no attack classes recorded in this TUI view)",
                        Style::default().fg(Color::DarkGray),
                    )));
                }
                for (cls, hit) in rows {
                    let (glyph, style) = if *hit {
                        (
                            "▲ HIT  ",
                            Style::default()
                                .fg(Color::Rgb(239, 68, 68))
                                .add_modifier(Modifier::BOLD),
                        )
                    } else {
                        (
                            "■ CLEAR",
                            Style::default().fg(Color::Rgb(52, 211, 153)),
                        )
                    };
                    lines.push(Line::from(vec![
                        Span::styled(glyph, style),
                        Span::raw(" │ "),
                        Span::raw(cls.clone()),
                    ]));
                }
                (" Protocol & Cryptanalysis Coverage Matrix ".to_string(), lines)
            }
        }
    }

    fn build_detail_lines(&self) -> Vec<Line<'static>> {
        let mut lines: Vec<Line<'static>> = Vec::new();

        if let Some(f) = self.selected() {
            lines.push(Line::from(vec![
                Span::styled(
                    format!("[{}] ", f.code),
                    Style::default()
                        .fg(Color::Rgb(248, 113, 113))
                        .add_modifier(Modifier::BOLD),
                ),
                Span::styled(
                    format!("{} ({}/{})", f.target, f.pillar, f.strategy_id),
                    Style::default()
                        .fg(Color::Cyan)
                        .add_modifier(Modifier::BOLD),
                ),
            ]));
            lines.push(Line::from(format!("Summary : {}", f.message)));
            if let Some(ref w) = f.witness {
                lines.push(Line::from(vec![
                    Span::styled(
                        "Witness : ",
                        Style::default()
                            .fg(Color::Rgb(245, 180, 65))
                            .add_modifier(Modifier::BOLD),
                    ),
                    Span::raw(w.clone()),
                ]));
            }
            for step in &f.trace_steps {
                lines.push(Line::from(format!("  → {step}")));
            }
            if let Some(ref h) = f.repair_hint {
                lines.push(Line::from(vec![
                    Span::styled(
                        "Repair  : ",
                        Style::default()
                            .fg(Color::Rgb(52, 211, 153))
                            .add_modifier(Modifier::BOLD),
                    ),
                    Span::raw(h.clone()),
                ]));
            }
        } else {
            lines.push(Line::from(Span::styled(
                "No concrete attack witness selected.",
                Style::default().fg(Color::Gray),
            )));
        }

        lines.push(Line::from(""));

        if self.show_horizon {
            lines.push(Line::from(Span::styled(
                "Epistemic Horizon Receipt",
                Style::default()
                    .fg(Color::Rgb(245, 180, 65))
                    .add_modifier(Modifier::BOLD),
            )));
            lines.push(Line::from(format!(
                "  Verdict   : {}",
                self.horizon.verdict_label
            )));
            lines.push(Line::from(format!(
                "  Checked   : {} class(es)  ·  Unmodeled: {} class(es) (NOT ruled out)",
                self.horizon.searched_attacks.len(),
                self.horizon.unmodeled_classes.len()
            )));
            lines.push(Line::from(format!(
                "  Bounds    : {}",
                self.horizon.horizon_bounds
            )));
            for cls in &self.horizon.searched_attacks {
                lines.push(Line::from(format!("    ✓ {cls}")));
            }
            for cls in &self.horizon.unmodeled_classes {
                lines.push(Line::from(Span::styled(
                    format!("    - [unmodeled] {cls}"),
                    Style::default().fg(Color::DarkGray),
                )));
            }
        } else {
            lines.push(Line::from(Span::styled(
                "Epistemic Horizon Receipt: collapsed (press 'h' to show)",
                Style::default().fg(Color::DarkGray),
            )));
        }

        lines
    }
}

struct TerminalGuard;

impl Drop for TerminalGuard {
    fn drop(&mut self) {
        let _ = disable_raw_mode();
        let mut stdout = io::stdout();
        let _ = execute!(stdout, LeaveAlternateScreen);
    }
}

/// Launch the interactive Ratatui Attack Explorer when connected to a real TTY.
/// Returns `Ok(true)` if the interactive TUI ran and exited normally, or `Ok(false)`
/// if stdin/stdout is not a TTY so the caller can cleanly fall back to text output.
pub fn run_attack_tui(app: &mut AttackTuiApp) -> io::Result<bool> {
    if !io::stdout().is_terminal() || !io::stdin().is_terminal() {
        return Ok(false);
    }

    enable_raw_mode()?;
    let _guard = TerminalGuard;
    let mut stdout = io::stdout();
    execute!(stdout, EnterAlternateScreen)?;
    let backend = CrosstermBackend::new(stdout);
    let mut terminal: Terminal<CrosstermBackend<Stdout>> = Terminal::new(backend)?;

    loop {
        terminal.draw(|frame| app.render(frame))?;
        if event::poll(Duration::from_millis(100))?
            && let Event::Key(key) = event::read()?
        {
            if key.kind != KeyEventKind::Press {
                continue;
            }
            if matches!(key.code, KeyCode::Char('c'))
                && key.modifiers.contains(KeyModifiers::CONTROL)
            {
                app.should_quit = true;
                break;
            }
            if app.handle_key(key.code) {
                break;
            }
        }
    }
    Ok(true)
}
