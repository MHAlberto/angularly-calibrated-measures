# ACMGI-001 · Angular Illumination of the Square

[Paper](paper.pdf) · [Source](latex/paper.tex) · [Proof review](notes/review.md) · [Logical dependencies](notes/axioms.txt)

For $n$ boundary lights the least common aperture is $\pi/(2n)$. The least total aperture is $\pi/2$. The paper also studies equality, source multiplicities and extremal measures.

## Reproduction

Run these commands from this directory with pdfLaTeX, elan and Python 3.10 or newer.

```sh
(cd latex && pdflatex -halt-on-error paper.tex && pdflatex -halt-on-error paper.tex && cp paper.pdf ..)
(cd lean && lake exe cache get && lake build)
python experiments/incidence.py
```

Lean and Mathlib are pinned to 4.28.0. The module names and comments in the square proof retain the original Spanish terminology. The Python calculation uses floating-point clipping for the cell arrangement and exact binary arithmetic for the resulting matrix.
