<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/acmgi-dark.svg">
    <img src="assets/acmgi-light.svg" width="188" alt="A square, its incircle and six equal sectors from one vertex">
  </picture>
</p>

# ACMGI
## Angularly Calibrated Measures and Geometric Illumination

A mathematical research project by **M. H. Alberto**.

If you had six lights to illuminate an entire square, would you put them together at a corner or spread them along the boundary? The drawing above gives one solution. Each light opens through **15°**. The harder question is whether a different arrangement could do better.

## Articles

| ID | Article | PDF | Verification |
| --- | --- | --- | --- |
| ACMGI-000 | [How Much Light Does a Square Need?](research/00-square-primer/) | [Read PDF](research/00-square-primer/paper.pdf) | [Worked checks](research/00-square-primer/verification.md) |
| ACMGI-001 | [Angular Illumination of the Square](research/01-square-illumination/) | [Read PDF](research/01-square-illumination/paper.pdf) | [Proof review](research/01-square-illumination/notes/review.md) · [Lean 4](research/01-square-illumination/lean/Iluminacion.lean) |
| ACMGI-002 | [Angular Illumination of Convex Polygons](research/02-convex-polygons/) | Planned | Pending |

Start with **ACMGI-000** for twenty figures, worked examples and a [grid experiment](research/00-square-primer/experiments/grid.py). **ACMGI-001** develops the measure on the inscribed disk and studies the geometry of equality.

## About the research

I started with a question about the square and experimented with different placements. I wanted to see how far AI could help me generalize a problem of my own and learn how to conduct a sustained mathematical investigation.

I write with AI assistance, maintain the project and review each result by hand. The verification notes distinguish mathematical arguments, numerical evidence and statements checked by Lean.

- **Python** reconstructs the cells of an arrangement and tests candidate covers.
- **Lean 4 and Mathlib** check precise theorem statements and their proofs.
- **LaTeX and TikZ** keep the papers and their geometric figures reproducible.

[Motivation](research/00-square-primer/motivation.md) · [Research programme](ROADMAP.md) · [Bibliography](bibliography/) · [Citation](CITATION.cff)
