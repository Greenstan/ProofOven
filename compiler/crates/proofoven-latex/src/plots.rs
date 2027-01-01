use crate::cryptocode;
use serde::{Deserialize, Serialize};

/// A single plotted curve/series for SVG and PGFPlots export.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PlotSeries {
    pub label: String,
    pub points: Vec<(f64, f64)>,
    pub color_hex: Option<String>,
}

/// Complete specification of a 2D publication plot for SVG and PGFPlots export.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PlotSpec {
    pub title: String,
    pub x_label: String,
    pub y_label: String,
    pub series: Vec<PlotSeries>,
}

const DEFAULT_PLOT_PALETTE: &[&str] = &[
    "#2563eb", "#dc2626", "#059669", "#d97706", "#7c3aed", "#0891b2",
];

/// Escape text safely for XML / SVG attribute and element bodies.
fn escape_xml(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    for ch in input.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            _ => out.push(ch),
        }
    }
    out
}

/// Normalize an optional `#RGB` or `#RRGGBB` hex color into a 6-digit uppercase hex body
/// (without leading `#`), falling back to the default palette entry for `idx`.
fn resolve_hex_color(color_hex: Option<&str>, idx: usize) -> String {
    if let Some(raw) = color_hex {
        let trimmed = raw.trim().trim_start_matches('#');
        if trimmed.len() == 6 && trimmed.chars().all(|c| c.is_ascii_hexdigit()) {
            return trimmed.to_ascii_uppercase();
        }
        if trimmed.len() == 3 && trimmed.chars().all(|c| c.is_ascii_hexdigit()) {
            let mut expanded = String::with_capacity(6);
            for ch in trimmed.chars() {
                let up = ch.to_ascii_uppercase();
                expanded.push(up);
                expanded.push(up);
            }
            return expanded;
        }
    }
    DEFAULT_PLOT_PALETTE[idx % DEFAULT_PLOT_PALETTE.len()]
        .trim_start_matches('#')
        .to_ascii_uppercase()
}

/// Format a finite numeric value cleanly for tick labels / coordinates without `-0.0`.
fn format_plot_number(val: f64) -> String {
    let clean = if !val.is_finite() || val.abs() < 1e-12 {
        0.0
    } else {
        val
    };
    if (clean - clean.round()).abs() < 1e-6 && clean.abs() < 1e9 {
        format!("{:.0}", clean.round())
    } else if clean.abs() >= 100.0 {
        format!("{clean:.1}")
    } else {
        let s = format!("{clean:.2}");
        s.trim_end_matches('0').trim_end_matches('.').to_string()
    }
}

/// Compute safe finite `(x_min, x_max, y_min, y_max)` bounds over all finite points in `spec`.
/// Returns `None` when there are zero finite points across all series.
fn compute_plot_bounds(series_points: &[Vec<(f64, f64)>]) -> Option<(f64, f64, f64, f64)> {
    let mut x_min = f64::INFINITY;
    let mut x_max = f64::NEG_INFINITY;
    let mut y_min = f64::INFINITY;
    let mut y_max = f64::NEG_INFINITY;
    let mut count = 0usize;

    for pts in series_points {
        for &(x, y) in pts {
            if x.is_finite() && y.is_finite() {
                x_min = x_min.min(x);
                x_max = x_max.max(x);
                y_min = y_min.min(y);
                y_max = y_max.max(y);
                count += 1;
            }
        }
    }

    if count == 0 {
        return None;
    }

    if (x_max - x_min).abs() < 1e-12 {
        let pad = (x_min.abs() * 0.1).max(1.0);
        x_min -= pad;
        x_max += pad;
    }

    if (y_max - y_min).abs() < 1e-12 {
        let pad = (y_min.abs() * 0.1).max(1.0);
        y_min -= pad;
        y_max += pad;
    } else {
        let margin = (y_max - y_min) * 0.06;
        y_min -= margin;
        y_max += margin;
    }

    Some((x_min, x_max, y_min, y_max))
}

/// Render a `PlotSpec` into a clean, self-contained, XML-escaped SVG chart
/// (`viewBox="0 0 720 420"`) with title, gridlines, tick labels, multi-series
/// `<polyline>` + `<circle>` data markers, and a color legend.
///
/// Gracefully handles empty series, single points, constant/flat axes, and
/// filters out non-finite values so `NaN`/`inf` never appear in output.
pub fn render_plot_svg(spec: &PlotSpec) -> String {
    const WIDTH: f64 = 720.0;
    const HEIGHT: f64 = 420.0;
    const PAD_LEFT: f64 = 76.0;
    const PAD_RIGHT: f64 = 32.0;
    const PAD_TOP: f64 = 52.0;
    const PAD_BOTTOM: f64 = 66.0;

    let plot_w = WIDTH - PAD_LEFT - PAD_RIGHT;
    let plot_h = HEIGHT - PAD_TOP - PAD_BOTTOM;

    let clean_series: Vec<Vec<(f64, f64)>> = spec
        .series
        .iter()
        .map(|s| {
            s.points
                .iter()
                .copied()
                .filter(|(x, y)| x.is_finite() && y.is_finite())
                .collect()
        })
        .collect();

    let bounds = compute_plot_bounds(&clean_series);
    let (x_min, x_max, y_min, y_max) = bounds.unwrap_or((0.0, 1.0, 0.0, 1.0));
    let x_span = (x_max - x_min).max(1e-9);
    let y_span = (y_max - y_min).max(1e-9);

    let map_x = |x: f64| -> f64 { PAD_LEFT + ((x - x_min) / x_span) * plot_w };
    let map_y = |y: f64| -> f64 { PAD_TOP + plot_h - ((y - y_min) / y_span) * plot_h };

    let title_xml = escape_xml(&spec.title);
    let x_label_xml = escape_xml(&spec.x_label);
    let y_label_xml = escape_xml(&spec.y_label);

    let mut svg = String::with_capacity(2048);
    svg.push_str(&format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 720 420\" width=\"720\" height=\"420\" role=\"img\" aria-label=\"{title_xml}\">\n"
    ));
    svg.push_str(&format!("  <title>{title_xml}</title>\n"));
    svg.push_str(
        "  <style>\n\
         \x20   .po-title { font: 700 15px system-ui, -apple-system, sans-serif; fill: #0f172a; }\n\
         \x20   .po-axis-label { font: 600 12px system-ui, -apple-system, sans-serif; fill: #334155; }\n\
         \x20   .po-tick { font: 400 11px ui-monospace, SFMono-Regular, monospace; fill: #475569; }\n\
         \x20   .po-legend { font: 500 11px system-ui, -apple-system, sans-serif; fill: #1e293b; }\n\
         \x20 </style>\n",
    );

    // Canvas & plot frame
    svg.push_str(
        "  <rect x=\"0\" y=\"0\" width=\"720\" height=\"420\" rx=\"8\" fill=\"#ffffff\" stroke=\"#e2e8f0\" stroke-width=\"1\" />\n",
    );
    svg.push_str(&format!(
        "  <rect x=\"{PAD_LEFT:.1}\" y=\"{PAD_TOP:.1}\" width=\"{plot_w:.1}\" height=\"{plot_h:.1}\" fill=\"#f8fafc\" stroke=\"#cbd5e1\" stroke-width=\"1\" />\n"
    ));

    // Title
    svg.push_str(&format!(
        "  <text x=\"{:.1}\" y=\"29\" text-anchor=\"middle\" class=\"po-title\">{title_xml}</text>\n",
        WIDTH / 2.0
    ));

    // Gridlines & ticks (5 steps each axis)
    const TICKS: usize = 5;
    for i in 0..=TICKS {
        let frac = (i as f64) / (TICKS as f64);

        // Horizontal gridline + Y tick
        let y_val = y_min + frac * y_span;
        let py = PAD_TOP + plot_h - frac * plot_h;
        svg.push_str(&format!(
            "  <line x1=\"{PAD_LEFT:.1}\" y1=\"{py:.2}\" x2=\"{:.1}\" y2=\"{py:.2}\" stroke=\"#e2e8f0\" stroke-width=\"1\" stroke-dasharray=\"3,3\" />\n",
            PAD_LEFT + plot_w
        ));
        svg.push_str(&format!(
            "  <text x=\"{:.1}\" y=\"{:.2}\" text-anchor=\"end\" dominant-baseline=\"middle\" class=\"po-tick\">{}</text>\n",
            PAD_LEFT - 8.0,
            py,
            escape_xml(&format_plot_number(y_val))
        ));

        // Vertical gridline + X tick
        let x_val = x_min + frac * x_span;
        let px = PAD_LEFT + frac * plot_w;
        svg.push_str(&format!(
            "  <line x1=\"{px:.2}\" y1=\"{PAD_TOP:.1}\" x2=\"{px:.2}\" y2=\"{:.1}\" stroke=\"#e2e8f0\" stroke-width=\"1\" stroke-dasharray=\"3,3\" />\n",
            PAD_TOP + plot_h
        ));
        svg.push_str(&format!(
            "  <text x=\"{px:.2}\" y=\"{:.1}\" text-anchor=\"middle\" class=\"po-tick\">{}</text>\n",
            PAD_TOP + plot_h + 18.0,
            escape_xml(&format_plot_number(x_val))
        ));
    }

    // Solid axes
    svg.push_str(&format!(
        "  <line x1=\"{PAD_LEFT:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"#334155\" stroke-width=\"1.5\" />\n",
        PAD_TOP + plot_h,
        PAD_LEFT + plot_w,
        PAD_TOP + plot_h
    ));
    svg.push_str(&format!(
        "  <line x1=\"{PAD_LEFT:.1}\" y1=\"{PAD_TOP:.1}\" x2=\"{PAD_LEFT:.1}\" y2=\"{:.1}\" stroke=\"#334155\" stroke-width=\"1.5\" />\n",
        PAD_TOP + plot_h
    ));

    // Axis labels
    svg.push_str(&format!(
        "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" class=\"po-axis-label\">{x_label_xml}</text>\n",
        PAD_LEFT + plot_w / 2.0,
        HEIGHT - 16.0
    ));
    let y_label_cy = PAD_TOP + plot_h / 2.0;
    svg.push_str(&format!(
        "  <text x=\"20\" y=\"{y_label_cy:.1}\" text-anchor=\"middle\" transform=\"rotate(-90 20 {y_label_cy:.1})\" class=\"po-axis-label\">{y_label_xml}</text>\n"
    ));

    // Data series
    if bounds.is_none() {
        svg.push_str(&format!(
            "  <text x=\"{:.1}\" y=\"{:.1}\" text-anchor=\"middle\" class=\"po-tick\">No finite data points to display</text>\n",
            PAD_LEFT + plot_w / 2.0,
            PAD_TOP + plot_h / 2.0
        ));
    } else {
        for (idx, (series, pts)) in spec.series.iter().zip(clean_series.iter()).enumerate() {
            if pts.is_empty() {
                continue;
            }
            let color = format!("#{}", resolve_hex_color(series.color_hex.as_deref(), idx));
            let label_xml = escape_xml(&series.label);

            let mut poly_pts = String::new();
            for (p_i, &(x, y)) in pts.iter().enumerate() {
                if p_i > 0 {
                    poly_pts.push(' ');
                }
                poly_pts.push_str(&format!("{:.2},{:.2}", map_x(x), map_y(y)));
            }
            svg.push_str(&format!(
                "  <polyline fill=\"none\" stroke=\"{color}\" stroke-width=\"2.4\" stroke-linejoin=\"round\" stroke-linecap=\"round\" points=\"{poly_pts}\" />\n"
            ));

            for &(x, y) in pts {
                let px = map_x(x);
                let py = map_y(y);
                svg.push_str(&format!(
                    "  <circle cx=\"{px:.2}\" cy=\"{py:.2}\" r=\"3.5\" fill=\"{color}\" stroke=\"#ffffff\" stroke-width=\"1.2\"><title>{label_xml}: ({}, {})</title></circle>\n",
                    escape_xml(&format_plot_number(x)),
                    escape_xml(&format_plot_number(y))
                ));
            }
        }
    }

    // Legend box (top-left inside plot area)
    if !spec.series.is_empty() {
        let max_chars = spec
            .series
            .iter()
            .map(|s| s.label.chars().count())
            .max()
            .unwrap_or(6);
        let box_w = ((max_chars as f64) * 6.8 + 40.0).clamp(110.0, 260.0);
        let row_h = 18.0;
        let box_h = (spec.series.len() as f64) * row_h + 12.0;
        let lx = PAD_LEFT + 12.0;
        let ly = PAD_TOP + 10.0;

        svg.push_str(&format!(
            "  <g class=\"po-legend-box\">\n    <rect x=\"{lx:.1}\" y=\"{ly:.1}\" width=\"{box_w:.1}\" height=\"{box_h:.1}\" rx=\"4\" fill=\"#ffffff\" fill-opacity=\"0.92\" stroke=\"#cbd5e1\" stroke-width=\"1\" />\n"
        ));
        for (idx, series) in spec.series.iter().enumerate() {
            let color = format!("#{}", resolve_hex_color(series.color_hex.as_deref(), idx));
            let ry = ly + 15.0 + (idx as f64) * row_h;
            svg.push_str(&format!(
                "    <line x1=\"{:.1}\" y1=\"{ry:.1}\" x2=\"{:.1}\" y2=\"{ry:.1}\" stroke=\"{color}\" stroke-width=\"2.5\" />\n",
                lx + 8.0,
                lx + 24.0
            ));
            svg.push_str(&format!(
                "    <circle cx=\"{:.1}\" cy=\"{ry:.1}\" r=\"2.8\" fill=\"{color}\" />\n",
                lx + 16.0
            ));
            svg.push_str(&format!(
                "    <text x=\"{:.1}\" y=\"{:.1}\" dominant-baseline=\"middle\" class=\"po-legend\">{}</text>\n",
                lx + 30.0,
                ry,
                escape_xml(&series.label)
            ));
        }
        svg.push_str("  </g>\n");
    }

    svg.push_str("</svg>\n");
    svg
}

/// Render a `PlotSpec` into a publication-ready LaTeX PGFPlots `tikzpicture`
/// with properly escaped labels, major gridlines, legend, and finite coordinates.
pub fn render_plot_pgfplots(spec: &PlotSpec) -> String {
    let title_tex = cryptocode::escape_latex_text(&spec.title);
    let x_label_tex = cryptocode::escape_latex_text(&spec.x_label);
    let y_label_tex = cryptocode::escape_latex_text(&spec.y_label);

    let mut out = String::with_capacity(1024);
    out.push_str("% GENERATED BY ProofOven — PGFPlots Export\n");
    out.push_str("% Required: \\usepackage{pgfplots}\\pgfplotsset{compat=1.18}\n");

    // Define custom HTML colors for each series so LaTeX matches SVG colors cleanly.
    for (idx, series) in spec.series.iter().enumerate() {
        let hex = resolve_hex_color(series.color_hex.as_deref(), idx);
        out.push_str(&format!("\\definecolor{{poSeries{idx}}}{{HTML}}{{{hex}}}\n"));
    }

    out.push_str("\\begin{tikzpicture}\n");
    out.push_str("\\begin{axis}[\n");
    out.push_str(&format!("  title={{{title_tex}}},\n"));
    out.push_str(&format!("  xlabel={{{x_label_tex}}},\n"));
    out.push_str(&format!("  ylabel={{{y_label_tex}}},\n"));
    out.push_str("  grid=major,\n");
    out.push_str("  legend pos=north west,\n");
    out.push_str("  width=0.92\\linewidth,\n");
    out.push_str("  height=0.58\\linewidth\n");
    out.push_str("]\n");

    let mut emitted_any = false;
    for (idx, series) in spec.series.iter().enumerate() {
        let finite_pts: Vec<(f64, f64)> = series
            .points
            .iter()
            .copied()
            .filter(|(x, y)| x.is_finite() && y.is_finite())
            .collect();
        if finite_pts.is_empty() {
            continue;
        }
        emitted_any = true;
        let coords: String = finite_pts
            .iter()
            .map(|&(x, y)| {
                format!(
                    "({}, {})",
                    format_plot_number(x),
                    format_plot_number(y)
                )
            })
            .collect::<Vec<_>>()
            .join(" ");
        out.push_str(&format!(
            "  \\addplot+[mark=*, color=poSeries{idx}, thick] coordinates {{ {coords} }};\n"
        ));
        out.push_str(&format!(
            "  \\addlegendentry{{{}}}\n",
            cryptocode::escape_latex_text(&series.label)
        ));
    }

    if !emitted_any {
        out.push_str("  % (no finite data points)\n");
    }

    out.push_str("\\end{axis}\n");
    out.push_str("\\end{tikzpicture}\n");
    out
}
