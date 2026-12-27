//! Terminal Unicode Braille (`U+2800..U+28FF`) bit-security curve plotter.

/// Dot bitmasks for a 2x4 Braille cell indexed by `[dy][dx]`.
///
/// Unicode Braille dot numbering:
/// ```text
/// (0,0)=0x01  (1,0)=0x08
/// (0,1)=0x02  (1,1)=0x10
/// (0,2)=0x04  (1,2)=0x20
/// (0,3)=0x40  (1,3)=0x80
/// ```
const BRAILLE_DOTS: [[u8; 2]; 4] = [
    [0x01, 0x08],
    [0x02, 0x10],
    [0x04, 0x20],
    [0x40, 0x80],
];

/// Render a multi-line Unicode Braille curve plot with Y-axis labels, X-axis bounds,
/// and an optional horizontal target security line (e.g. `128 b`).
pub fn render_braille_curve(
    title: &str,
    points: &[(f64, f64)],
    width_chars: usize,
    height_chars: usize,
    target_y: Option<f64>,
) -> String {
    let w_chars = width_chars.max(8);
    let h_chars = height_chars.max(4);
    let px_w = w_chars * 2;
    let px_h = h_chars * 4;

    let mut out = String::new();
    out.push_str(title);
    out.push('\n');

    if points.is_empty() {
        out.push_str("  (no data points)\n");
        return out;
    }

    let mut sorted: Vec<(f64, f64)> = points
        .iter()
        .copied()
        .filter(|(x, y)| x.is_finite() && y.is_finite())
        .collect();
    if sorted.is_empty() {
        out.push_str("  (no finite data points)\n");
        return out;
    }
    sorted.sort_by(|a, b| a.0.total_cmp(&b.0));

    let x_min = sorted.first().map(|p| p.0).unwrap_or(0.0);
    let x_max = sorted.last().map(|p| p.0).unwrap_or(1.0);
    let mut y_min = sorted
        .iter()
        .map(|p| p.1)
        .fold(f64::INFINITY, f64::min);
    let mut y_max = sorted
        .iter()
        .map(|p| p.1)
        .fold(f64::NEG_INFINITY, f64::max);

    if let Some(ty) = target_y {
        if ty.is_finite() {
            y_min = y_min.min(ty);
            y_max = y_max.max(ty);
        }
    }

    // Ensure non-zero spans.
    let x_span = if (x_max - x_min).abs() < 1e-9 {
        1.0
    } else {
        x_max - x_min
    };
    if (y_max - y_min).abs() < 1e-9 {
        y_min = (y_min - 10.0).max(0.0);
        y_max += 10.0;
    } else {
        let pad = (y_max - y_min) * 0.05;
        y_min = (y_min - pad).max(0.0);
        y_max += pad;
    }
    let y_span = (y_max - y_min).max(1e-9);

    let mut grid = vec![vec![0u8; w_chars]; h_chars];

    let mut set_px = |px: usize, py: usize| {
        if px < px_w && py < px_h {
            let cx = px / 2;
            let cy = py / 4;
            let dx = px % 2;
            let dy = py % 4;
            grid[cy][cx] |= BRAILLE_DOTS[dy][dx];
        }
    };

    let map_x = |x: f64| -> usize {
        let norm = ((x - x_min) / x_span).clamp(0.0, 1.0);
        (norm * ((px_w - 1) as f64)).round() as usize
    };
    let map_y = |y: f64| -> usize {
        let norm = ((y - y_min) / y_span).clamp(0.0, 1.0);
        // py = 0 is top (y_max), py = px_h - 1 is bottom (y_min)
        ((1.0 - norm) * ((px_h - 1) as f64)).round() as usize
    };

    // Draw optional horizontal dashed target line.
    let mut target_row: Option<usize> = None;
    if let Some(ty) = target_y {
        if ty.is_finite() {
            let py = map_y(ty);
            target_row = Some(py / 4);
            for px in (0..px_w).step_by(3) {
                set_px(px, py);
            }
        }
    }

    // Draw curve using Bresenham segments between consecutive points.
    if sorted.len() == 1 {
        set_px(map_x(sorted[0].0), map_y(sorted[0].1));
    } else {
        for pair in sorted.windows(2) {
            let x0 = map_x(pair[0].0) as isize;
            let y0 = map_y(pair[0].1) as isize;
            let x1 = map_x(pair[1].0) as isize;
            let y1 = map_y(pair[1].1) as isize;
            draw_line(x0, y0, x1, y1, &mut set_px);
        }
    }

    // Render rows with Y-axis labels.
    let mid_row = h_chars / 2;
    for (row, cells) in grid.iter().enumerate() {
        let label = if row == 0 {
            format!("{:>5.0} b ┤", y_max)
        } else if row == h_chars - 1 {
            format!("{:>5.0} b ┤", y_min)
        } else if row == mid_row {
            format!("{:>5.0} b ┤", 0.5 * (y_min + y_max))
        } else {
            "        │".to_string()
        };
        out.push_str(&label);
        for &mask in cells {
            let ch = char::from_u32(0x2800 + u32::from(mask)).unwrap_or(' ');
            out.push(ch);
        }
        if let (Some(tr), Some(ty)) = (target_row, target_y) {
            if row == tr {
                out.push_str(&format!(" ← {:.0} b", ty));
            }
        }
        out.push('\n');
    }

    // Bottom X-axis border and min/max labels.
    out.push_str("        └");
    for _ in 0..w_chars {
        out.push('─');
    }
    out.push('\n');

    let left_lbl = format!("{:.0}", x_min);
    let right_lbl = format!("{:.0}", x_max);
    let gap = w_chars.saturating_sub(left_lbl.len() + right_lbl.len());
    out.push_str("         ");
    out.push_str(&left_lbl);
    for _ in 0..gap {
        out.push(' ');
    }
    out.push_str(&right_lbl);
    out.push('\n');

    out
}

fn draw_line<F>(mut x0: isize, mut y0: isize, x1: isize, y1: isize, set_px: &mut F)
where
    F: FnMut(usize, usize),
{
    let dx = (x1 - x0).abs();
    let sx = if x0 < x1 { 1 } else { -1 };
    let dy = -(y1 - y0).abs();
    let sy = if y0 < y1 { 1 } else { -1 };
    let mut err = dx + dy;

    loop {
        if x0 >= 0 && y0 >= 0 {
            set_px(x0 as usize, y0 as usize);
        }
        if x0 == x1 && y0 == y1 {
            break;
        }
        let e2 = 2 * err;
        if e2 >= dy {
            err += dy;
            x0 += sx;
        }
        if e2 <= dx {
            err += dx;
            y0 += sy;
        }
    }
}
