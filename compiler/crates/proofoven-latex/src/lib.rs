#![forbid(unsafe_code)]

pub mod cryptocode;
pub mod tables;
pub mod tikz;

mod export;
mod plots;

#[cfg(test)]
mod tests;

pub use proofoven_ir;
pub use proofoven_syntax;

pub use export::{
    LatexBundle, LatexStyle, build_provenance_header, check_drift, export_latex, generate_bibtex,
};
pub use plots::{PlotSeries, PlotSpec, render_plot_pgfplots, render_plot_svg};
