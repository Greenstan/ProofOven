use crossterm::event::{self, Event, KeyCode, KeyEventKind, KeyModifiers};
use crossterm::execute;
use crossterm::terminal::{
    disable_raw_mode, enable_raw_mode, EnterAlternateScreen, LeaveAlternateScreen,
};
use proofoven_eval::{PartyView, TraceEvent};
use ratatui::backend::CrosstermBackend;
use ratatui::layout::{Constraint, Direction, Layout};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, List, ListItem, ListState, Paragraph, Wrap};
use ratatui::{Frame, Terminal};
use std::collections::BTreeMap;
use std::io::{self, IsTerminal, Stdout};
use std::time::Duration;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FocusPane {
    Timeline,
    PartyInspector,
}

impl FocusPane {
    fn label(self) -> &'static str {
        match self {
            FocusPane::Timeline => "Timeline",
            FocusPane::PartyInspector => "Party Inspector",
        }
    }
}

pub struct TraceTuiApp {
    pub events: Vec<TraceEvent>,
    pub views: Vec<(String, PartyView)>,
    pub selected_step: usize,
    pub selected_party: usize,
    pub inspector_scroll: u16,
    pub focus: FocusPane,
    pub title: String,
}

impl TraceTuiApp {
    pub fn new(
        title: impl Into<String>,
        events: Vec<TraceEvent>,
        party_views: &BTreeMap<String, PartyView>,
    ) -> Self {
        let views: Vec<(String, PartyView)> = party_views
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        Self {
            events,
            views,
            selected_step: 0,
            selected_party: 0,
            inspector_scroll: 0,
            focus: FocusPane::Timeline,
            title: title.into(),
        }
    }

    pub fn step_forward(&mut self) {
        if !self.events.is_empty() {
            self.selected_step = (self.selected_step + 1).min(self.events.len() - 1);
        }
    }

    pub fn step_back(&mut self) {
        self.selected_step = self.selected_step.saturating_sub(1);
    }

    pub fn jump_start(&mut self) {
        self.selected_step = 0;
    }

    pub fn jump_end(&mut self) {
        if !self.events.is_empty() {
            self.selected_step = self.events.len() - 1;
        }
    }

    pub fn next_party(&mut self) {
        if !self.views.is_empty() {
            self.selected_party = (self.selected_party + 1) % self.views.len();
            self.inspector_scroll = 0;
        }
    }

    pub fn scroll_inspector_down(&mut self) {
        self.inspector_scroll = self.inspector_scroll.saturating_add(1);
    }

    pub fn scroll_inspector_up(&mut self) {
        self.inspector_scroll = self.inspector_scroll.saturating_sub(1);
    }

    pub fn toggle_focus(&mut self) {
        self.focus = match self.focus {
            FocusPane::Timeline => FocusPane::PartyInspector,
            FocusPane::PartyInspector => FocusPane::Timeline,
        };
    }

    pub fn current_round(&self) -> u64 {
        self.events
            .get(self.selected_step)
            .map(|e| e.round)
            .unwrap_or(0)
    }

    pub fn draw(&self, frame: &mut Frame) {
        let chunks = Layout::default()
            .direction(Direction::Vertical)
            .constraints([
                Constraint::Length(3),
                Constraint::Min(6),
                Constraint::Length(3),
            ])
            .split(frame.area());

        // Header banner
        let step_display = if self.events.is_empty() {
            "Step 0/0".to_string()
        } else {
            format!("Step {}/{}", self.selected_step + 1, self.events.len())
        };
        let header_line = Line::from(vec![
            Span::styled(
                "ProofOven Time-Travel Trace Debugger",
                Style::default()
                    .fg(Color::Rgb(245, 180, 65))
                    .add_modifier(Modifier::BOLD),
            ),
            Span::raw("  ·  "),
            Span::styled(&self.title, Style::default().fg(Color::White)),
            Span::raw("  ·  "),
            Span::styled(
                format!("{step_display} · Round {} · Focus: {}", self.current_round(), self.focus.label()),
                Style::default().fg(Color::Cyan),
            ),
        ]);
        let header = Paragraph::new(header_line).block(
            Block::default()
                .borders(Borders::ALL)
                .border_style(Style::default().fg(Color::Rgb(245, 180, 65))),
        );
        frame.render_widget(header, chunks[0]);

        // Two-column main area
        let body = Layout::default()
            .direction(Direction::Horizontal)
            .constraints([Constraint::Percentage(50), Constraint::Percentage(50)])
            .split(chunks[1]);

        let timeline_border = if self.focus == FocusPane::Timeline {
            Style::default().fg(Color::Rgb(245, 180, 65))
        } else {
            Style::default().fg(Color::DarkGray)
        };
        let inspector_border = if self.focus == FocusPane::PartyInspector {
            Style::default().fg(Color::Cyan)
        } else {
            Style::default().fg(Color::DarkGray)
        };

        // Left: chronological TraceEvent timeline
        let items: Vec<ListItem> = if self.events.is_empty() {
            vec![ListItem::new("(no trace events recorded)")]
        } else {
            self.events
                .iter()
                .enumerate()
                .map(|(idx, ev)| {
                    let party = ev.party.as_deref().unwrap_or("-");
                    let marker = if idx == self.selected_step { "▶ " } else { "  " };
                    let text = format!(
                        "{marker}#{} r{} [{}] {}: {}",
                        ev.step, ev.round, party, ev.kind, ev.detail
                    );
                    let style = if idx == self.selected_step {
                        Style::default()
                            .fg(Color::Black)
                            .bg(Color::Rgb(245, 180, 65))
                            .add_modifier(Modifier::BOLD)
                    } else if idx < self.selected_step {
                        Style::default().fg(Color::Gray)
                    } else {
                        Style::default().fg(Color::DarkGray)
                    };
                    ListItem::new(text).style(style)
                })
                .collect()
        };
        let list = List::new(items).block(
            Block::default()
                .title(format!(" Timeline ({} events) ", self.events.len()))
                .borders(Borders::ALL)
                .border_style(timeline_border),
        );
        let mut list_state = ListState::default();
        if !self.events.is_empty() {
            list_state.select(Some(self.selected_step));
        }
        frame.render_stateful_widget(list, body[0], &mut list_state);

        // Right: PartyView inspector up to current_round
        let inspector_lines = self.build_inspector_lines();
        let inspector = Paragraph::new(inspector_lines)
            .wrap(Wrap { trim: false })
            .scroll((self.inspector_scroll, 0))
            .block(
                Block::default()
                    .title(format!(
                        " PartyView Inspector (up to Round {}) ",
                        self.current_round()
                    ))
                    .borders(Borders::ALL)
                    .border_style(inspector_border),
            );
        frame.render_widget(inspector, body[1]);

        // Footer keybinding bar
        let footer = Paragraph::new(Line::from(vec![Span::styled(
            "↑/k: Back · ↓/j: Step · Home/End: Jump · Tab: Party · f: Focus · q: Quit",
            Style::default().fg(Color::Gray),
        )]))
        .block(
            Block::default()
                .borders(Borders::ALL)
                .border_style(Style::default().fg(Color::DarkGray)),
        );
        frame.render_widget(footer, chunks[2]);
    }

    fn build_inspector_lines(&self) -> Vec<Line<'static>> {
        if self.views.is_empty() {
            return vec![Line::from("(no party views recorded)")];
        }

        let cur_round = self.current_round();
        let has_events = !self.events.is_empty();
        let mut lines: Vec<Line<'static>> = Vec::new();

        // Party tab bar
        let mut tab_spans: Vec<Span<'static>> = vec![Span::raw("Parties: ")];
        for (idx, (name, _)) in self.views.iter().enumerate() {
            if idx > 0 {
                tab_spans.push(Span::raw("  "));
            }
            if idx == self.selected_party {
                tab_spans.push(Span::styled(
                    format!("[{name}]"),
                    Style::default()
                        .fg(Color::Cyan)
                        .add_modifier(Modifier::BOLD),
                ));
            } else {
                tab_spans.push(Span::styled(
                    name.clone(),
                    Style::default().fg(Color::DarkGray),
                ));
            }
        }
        lines.push(Line::from(tab_spans));
        lines.push(Line::from(""));

        let (party_name, pv) = &self.views[self.selected_party];
        // R4-UI-06: prevent leaking future-round Coins, RO Queries, Outputs, and Abort state
        // before the selected step reaches events for this party.
        let at_final_step = !has_events || self.selected_step + 1 >= self.events.len();
        let past_events: Vec<&TraceEvent> = if has_events {
            self.events.iter().take(self.selected_step + 1).collect()
        } else {
            Vec::new()
        };
        let party_has_event = |pred: &dyn Fn(&TraceEvent) -> bool| -> bool {
            at_final_step
                || past_events
                    .iter()
                    .any(|ev| ev.party.as_deref() == Some(party_name.as_str()) && pred(ev))
        };
        let coins_visible = party_has_event(&|ev| {
            let k = ev.kind.to_ascii_lowercase();
            k == "sample" || k == "coin" || k == "coins"
        });
        let ro_visible = party_has_event(&|ev| {
            let k = ev.kind.to_ascii_lowercase();
            k.contains("oracle") || k == "ro" || k.starts_with("ro_")
        });
        let outputs_visible = party_has_event(&|ev| {
            ev.kind.eq_ignore_ascii_case("output")
        });
        let abort_visible = party_has_event(&|ev| {
            ev.kind.eq_ignore_ascii_case("abort")
        });
        let max_sent_round = if at_final_step {
            u64::MAX
        } else {
            past_events
                .iter()
                .filter(|ev| {
                    ev.party.as_deref() == Some(party_name.as_str())
                        && ev.kind.to_ascii_lowercase().contains("send")
                })
                .map(|ev| ev.round)
                .max()
                .unwrap_or(0)
        };
        let max_recv_round = if at_final_step {
            u64::MAX
        } else {
            past_events
                .iter()
                .filter(|ev| {
                    ev.party.as_deref() == Some(party_name.as_str())
                        && (ev.kind.to_ascii_lowercase().contains("recv")
                            || ev.kind.to_ascii_lowercase().contains("send"))
                })
                .map(|ev| ev.round)
                .max()
                .unwrap_or(0)
        };

        lines.push(Line::from(Span::styled(
            "Inputs:",
            Style::default().add_modifier(Modifier::BOLD),
        )));
        if pv.inputs.is_empty() {
            lines.push(Line::from("  (none)"));
        } else {
            for (k, v) in &pv.inputs {
                lines.push(Line::from(format!("  {k} = {v}")));
            }
        }

        lines.push(Line::from(Span::styled(
            "Coins:",
            Style::default().add_modifier(Modifier::BOLD),
        )));
        if pv.coins.is_empty() || !coins_visible {
            lines.push(Line::from(if !pv.coins.is_empty() && !coins_visible {
                "  (sampled at a later step)"
            } else {
                "  (none)"
            }));
        } else {
            for (k, v) in &pv.coins {
                lines.push(Line::from(format!("  {k} <-$ {v}")));
            }
        }

        lines.push(Line::from(Span::styled(
            format!("Sent (round <= {cur_round}):"),
            Style::default().add_modifier(Modifier::BOLD),
        )));
        let sent_visible: Vec<_> = pv
            .sent
            .iter()
            .filter(|(r, _, _)| !has_events || (*r <= cur_round && *r <= max_sent_round))
            .collect();
        if sent_visible.is_empty() {
            lines.push(Line::from("  (none yet)"));
        } else {
            for (r, to, msg) in sent_visible {
                lines.push(Line::from(format!("  r{r} -> {to}: {msg}")));
            }
        }

        lines.push(Line::from(Span::styled(
            format!("Received (round <= {cur_round}):"),
            Style::default().add_modifier(Modifier::BOLD),
        )));
        let recv_visible: Vec<_> = pv
            .received
            .iter()
            .filter(|(r, _, _)| !has_events || (*r <= cur_round && *r <= max_recv_round))
            .collect();
        if recv_visible.is_empty() {
            lines.push(Line::from("  (none yet)"));
        } else {
            for (r, from, msg) in recv_visible {
                lines.push(Line::from(format!("  r{r} <- {from}: {msg}")));
            }
        }

        lines.push(Line::from(Span::styled(
            "RO Queries:",
            Style::default().add_modifier(Modifier::BOLD),
        )));
        if pv.ro_queries.is_empty() || !ro_visible {
            lines.push(Line::from(if !pv.ro_queries.is_empty() && !ro_visible {
                "  (queried at a later step)"
            } else {
                "  (none)"
            }));
        } else {
            for (oracle, input, output) in &pv.ro_queries {
                lines.push(Line::from(format!("  {oracle}({input}) = {output}")));
            }
        }

        lines.push(Line::from(Span::styled(
            "Outputs:",
            Style::default().add_modifier(Modifier::BOLD),
        )));
        if pv.outputs.is_empty() || !outputs_visible {
            lines.push(Line::from(if !pv.outputs.is_empty() && !outputs_visible {
                "  (emitted at a later step)"
            } else {
                "  (none)"
            }));
        } else {
            for out in &pv.outputs {
                lines.push(Line::from(format!("  {out}")));
            }
        }

        if let Some(ref reason) = pv.aborted
            && abort_visible
        {
            lines.push(Line::from(Span::styled(
                format!("ABORTED: {reason}"),
                Style::default()
                    .fg(Color::Red)
                    .add_modifier(Modifier::BOLD),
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

/// Launch the interactive Ratatui Time-Travel Trace Debugger when connected to a real TTY.
/// Returns `Ok(true)` if the interactive TUI ran and exited normally, or `Ok(false)` if
/// stdin/stdout is not a TTY so the caller can fall back cleanly (`R4-UI-06`).
pub fn run_trace_tui(app: &mut TraceTuiApp) -> io::Result<bool> {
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
        terminal.draw(|frame| app.draw(frame))?;
        if event::poll(Duration::from_millis(100))?
            && let Event::Key(key) = event::read()?
        {
            if key.kind != KeyEventKind::Press {
                continue;
            }
            match key.code {
                KeyCode::Char('q') | KeyCode::Esc => break,
                KeyCode::Char('c') if key.modifiers.contains(KeyModifiers::CONTROL) => break,
                KeyCode::Down | KeyCode::Char('j') => {
                    if app.focus == FocusPane::PartyInspector {
                        app.scroll_inspector_down();
                    } else {
                        app.step_forward();
                    }
                }
                KeyCode::Up | KeyCode::Char('k') => {
                    if app.focus == FocusPane::PartyInspector {
                        app.scroll_inspector_up();
                    } else {
                        app.step_back();
                    }
                }
                KeyCode::Home | KeyCode::Char('g') => {
                    if app.focus == FocusPane::PartyInspector {
                        app.inspector_scroll = 0;
                    } else {
                        app.jump_start();
                    }
                }
                KeyCode::End | KeyCode::Char('G') => app.jump_end(),
                KeyCode::Tab => app.next_party(),
                KeyCode::Char('f') => app.toggle_focus(),
                _ => {}
            }
        }
    }
    Ok(true)
}
