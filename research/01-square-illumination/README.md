# ACMGI-001 · Angular Illumination of the Square

**M. H. Alberto** · Sharp bounds, calibration and rigidity

[Paper](paper.pdf) · [LaTeX](latex/paper.tex) · [Advanced proof review](notes/review.md) · [Lean dependencies](notes/axioms.txt) · [Illustrated introduction](../00-square-primer/)

For $n$ lights at boundary points of a square, the minimum common aperture is $\pi/(2n)$. For prescribed source multiplicities, Theorem 5.8 distinguishes equality of infima from the existence of an optimal arrangement. Theorem 5.10 gives one finite algebraic rule for the value and attainment of every partition. Its use of classical real quantifier elimination is explained in the [verification notes](notes/review.md#theorem-510--one-rule-for-every-partition).

| Question | Method | Evidence |
| --- | --- | --- |
| How small can the angles be? | Weighted disk measure | [Lean](lean/ACMGI/Rigidity.lean) |
| Which configurations attain equality? | Transition chords | [Analytical review](notes/review.md#equality-and-transition-chords) |
| What if two origins carry $m\ge k$ lights? | Project all missing segments from the second point | [Theorem 5.5](lean/ACMGI/TwoOrigins.lean) |
| What if all three sources are distinct? | Count visits to the four corners | [Theorem 5.9](lean/ACMGI/Visits.lean) |
| Can distinct origins merge in the limit? | Compactness and a local corner test | [Balanced partitions](notes/review.md#theorem-58--balanced-partitions) |
| What does the binary incidence matrix count? | Cell clipping and elimination | [Python](experiments/incidence.py) |
| Can calibration survive a non-radial perturbation? | Polynomial moments | [Exact rational check](experiments/kernel.py) |

[Partition table through n = 10](notes/partitions.csv) · [Complete proof of Theorem 5.8](lean/ACMGI/Criterion.lean) · [Universal criterion](lean/ACMGI/Universal.lean) · [Finite endpoint rule](lean/ACMGI/Selection.lean)

## Reproduction

Run these commands from this directory with pdfLaTeX, elan and Python 3.10 or newer.

```sh
(cd latex && pdflatex -halt-on-error paper.tex && pdflatex -halt-on-error paper.tex && cp paper.pdf ..)
(cd lean && lake exe cache get && lake build)
python experiments/incidence.py
python experiments/kernel.py
python experiments/partitions.py --through 10
python experiments/test_partitions.py
```

Lean and Mathlib are pinned to 4.28.0. The [verification guide](notes/review.md#checked-by-lean) maps English declarations to the manuscript and records outstanding claims. The Python scripts depend only on the standard library.
