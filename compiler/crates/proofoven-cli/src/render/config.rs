use owo_colors::OwoColorize;
use proofoven_ir::OvenVerdict;
use std::io::IsTerminal;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    Rich,
    Plain,
    Json,
    Sarif,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ColorMode {
    Auto,
    Always,
    Never,
}

#[derive(Debug, Clone)]
pub struct RenderConfig {
    pub format: OutputFormat,
    pub color: ColorMode,
    pub quiet: bool,
    pub verbose: bool,
    pub use_color: bool,
}

impl RenderConfig {
    pub fn new(format: OutputFormat, color: ColorMode, quiet: bool, verbose: bool) -> Self {
        let no_color_env = std::env::var("NO_COLOR")
            .ok()
            .is_some_and(|v| !v.is_empty());
        let use_color = match format {
            OutputFormat::Json | OutputFormat::Plain | OutputFormat::Sarif => false,
            OutputFormat::Rich => match color {
                ColorMode::Never => false,
                ColorMode::Always => !no_color_env || std::env::var("NO_COLOR").is_err(),
                ColorMode::Auto => !no_color_env && std::io::stdout().is_terminal(),
            },
        };
        // Strictly honor NO_COLOR even if user explicitly passes --color always.
        let use_color = if no_color_env { false } else { use_color };
        Self {
            format,
            color,
            quiet,
            verbose,
            use_color,
        }
    }

    pub fn is_json(&self) -> bool {
        self.format == OutputFormat::Json
    }

    pub fn is_sarif(&self) -> bool {
        self.format == OutputFormat::Sarif
    }

    pub fn paint_rgb(&self, text: &str, r: u8, g: u8, b: u8) -> String {
        if self.use_color {
            format!("{}", text.truecolor(r, g, b))
        } else {
            text.to_string()
        }
    }

    pub fn bold_rgb(&self, text: &str, r: u8, g: u8, b: u8) -> String {
        if self.use_color {
            format!("{}", text.truecolor(r, g, b).bold())
        } else {
            text.to_string()
        }
    }

    pub fn bold(&self, text: &str) -> String {
        if self.use_color {
            format!("{}", text.bold())
        } else {
            text.to_string()
        }
    }

    pub fn dim(&self, text: &str) -> String {
        if self.use_color {
            format!("{}", text.dimmed())
        } else {
            text.to_string()
        }
    }

    pub fn gold(&self, text: &str) -> String {
        self.bold_rgb(text, 245, 180, 65)
    }

    pub fn cyan(&self, text: &str) -> String {
        self.paint_rgb(text, 125, 211, 252)
    }

    pub fn emerald(&self, text: &str) -> String {
        self.bold_rgb(text, 52, 211, 153)
    }

    pub fn amber(&self, text: &str) -> String {
        self.bold_rgb(text, 245, 194, 66)
    }

    pub fn orange(&self, text: &str) -> String {
        self.bold_rgb(text, 249, 115, 22)
    }

    pub fn crimson(&self, text: &str) -> String {
        self.bold_rgb(text, 239, 68, 68)
    }

    pub fn bright_red(&self, text: &str) -> String {
        self.bold_rgb(text, 255, 85, 85)
    }

    pub fn border(&self, text: &str) -> String {
        self.paint_rgb(text, 120, 115, 108)
    }

    pub fn verdict_badge(&self, verdict: OvenVerdict) -> String {
        let label = verdict.label();
        match verdict {
            OvenVerdict::Baked => self.emerald(label),
            OvenVerdict::Proofed => self.bold_rgb(label, 214, 196, 160),
            OvenVerdict::NoClaims => self.bold_rgb(label, 148, 163, 184),
            OvenVerdict::ParBaked => self.amber(label),
            OvenVerdict::Underbaked => self.bold_rgb(label, 56, 189, 248),
            OvenVerdict::BurntWeak => self.orange(label),
            OvenVerdict::Burnt => self.crimson(label),
            OvenVerdict::Raw => self.bright_red(label),
        }
    }

    pub fn verdict_border_rgb(&self, verdict: OvenVerdict) -> (u8, u8, u8) {
        match verdict {
            OvenVerdict::Baked => (52, 211, 153),
            OvenVerdict::Proofed => (214, 196, 160),
            OvenVerdict::NoClaims => (148, 163, 184),
            OvenVerdict::ParBaked => (245, 194, 66),
            OvenVerdict::Underbaked => (56, 189, 248),
            OvenVerdict::BurntWeak => (249, 115, 22),
            OvenVerdict::Burnt => (239, 68, 68),
            OvenVerdict::Raw => (255, 85, 85),
        }
    }

    pub fn print_json<T: serde::Serialize>(&self, value: &T) {
        match serde_json::to_string_pretty(value) {
            Ok(s) => println!("{s}"),
            Err(e) => eprintln!("failed to serialize JSON output: {e}"),
        }
    }

    pub fn brand_wordmark(&self) -> String {
        if !self.use_color {
            return "ProofOven".to_string();
        }
        // Warm hearth gradient matching website/public/og-image.svg (#FFF1A8 -> #FF781F)
        let chars = ['P', 'r', 'o', 'o', 'f', 'O', 'v', 'e', 'n'];
        let colors: [(u8, u8, u8); 9] = [
            (255, 241, 168),
            (255, 224, 128),
            (255, 206, 94),
            (255, 185, 51),
            (255, 168, 42),
            (255, 152, 36),
            (255, 136, 32),
            (255, 124, 30),
            (232, 74, 20),
        ];
        let mut out = String::new();
        for (ch, (r, g, b)) in chars.iter().zip(colors.iter()) {
            out.push_str(&format!("{}", ch.truecolor(*r, *g, *b).bold()));
        }
        out
    }

    pub fn prompt(&self, text: &str) -> String {
        self.bold_rgb(text, 255, 168, 42)
    }
}

/// Renders the compact ProofOven hearth + chimney smoke-key logo banner
/// (inspired by modern TUI developer tools like Claude Code / Antigravity).
pub fn render_logo_banner(cfg: &RenderConfig, subtitle: &str, hint: Option<&str>) -> String {
    let version = env!("CARGO_PKG_VERSION");
    let smoke = |s: &str| cfg.paint_rgb(s, 150, 156, 168);
    let chimney = |s: &str| cfg.paint_rgb(s, 234, 159, 83);
    let dome = |s: &str| cfg.paint_rgb(s, 247, 229, 197);
    let flame_hi = |s: &str| cfg.bold_rgb(s, 255, 241, 168);
    let flame_mid = |s: &str| cfg.bold_rgb(s, 255, 157, 46);
    let flame_lo = |s: &str| cfg.bold_rgb(s, 232, 74, 20);
    let base = |s: &str| cfg.bold_rgb(s, 200, 114, 46);

    let line1 = format!(
        "      {}   {}  {}",
        smoke("o─┬┬"),
        cfg.brand_wordmark(),
        cfg.dim(&format!("v{version}"))
    );
    let line2 = format!(
        "      {}      {}",
        smoke("·"),
        cfg.paint_rgb(subtitle, 196, 186, 174)
    );
    let line3 = match hint {
        Some(h) => format!("    {}      {}", chimney("▄█▄"), cfg.dim(h)),
        None => format!("    {}", chimney("▄█▄")),
    };
    let line4 = format!(
        "  {}{}{}   {}",
        dome("▄█████"),
        chimney("█"),
        dome("▄"),
        cfg.dim("────────────────────────────────────────")
    );
    let line5 = format!(
        " {}{}{}{}{}",
        dome("███"),
        chimney("▄"),
        flame_hi("▲"),
        chimney("▄"),
        dome("███")
    );
    let line6 = format!(
        " {}{}{}{}{}{}",
        dome("██"),
        chimney("█"),
        flame_lo("("),
        flame_mid("●"),
        flame_lo(")"),
        format!("{}{}", chimney("█"), dome("██"))
    );
    let line7 = format!(" {}", base("▀▀▀▀▀▀▀▀▀"));

    format!("\n{line1}\n{line2}\n{line3}\n{line4}\n{line5}\n{line6}\n{line7}\n\n")
}
