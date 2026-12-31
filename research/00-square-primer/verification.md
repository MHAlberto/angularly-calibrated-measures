# ACMGI-000 · Worked checks

This introduction uses the model of [ACMGI-001](../01-square-illumination/). The examples can be checked independently of the illustrations.

| Example | Calculation | Scope |
| --- | --- | --- |
| Six equal beams | $6\cdot 15^\circ=90^\circ$ | Realized by the fan. The lower bound follows from the weighted theorem. |
| Two sources with four beams | Each diagonal half takes $2\cdot22.5^\circ=45^\circ$ | Opposite sources are covered by the Lean construction. |
| Two ten-degree beams | Areas are $\tan(10^\circ)/2$ and $1-\tan(40^\circ)$ | The first is about 0.0882, the second about 0.1609. |
| A uniform disk of mass $\pi/2$ | Along a diameter from a vertex the distances are $\sqrt2-1$ and $\sqrt2+1$ | The moment is $\sqrt2$, too large for calibration. |
| A midpoint source | $90^\circ-30^\circ/\sqrt2=68.7868\ldots^\circ$ | This is a necessary bound for the other lights. It does not guarantee coverage. |
| Six lights in three blocks | $3=2+1$ but no subset of $(4,1,1)$ sums to three | [Theorem 5.8](../01-square-illumination/lean/ACMGI/Criterion.lean) of ACMGI-001, verified in Lean. |

## Reading Figure 13

The line through $(-1,-1)$ has slope $1/5$. Its nearest point to the origin is $(2/13,-10/13)$. Thus $d^2=8/13$, $b^2=5/13$ and $s^2=18/13$. The resulting moment is exactly one.

## Three distinct origins and two groups

A lamp narrower than $45^\circ$ sees at most one vertex other than its own source. In a cover by three such lamps with distinct origins, all four corners would need a light from elsewhere. See Theorem 5.9. For the two-group examples use Theorem 5.5 with $m\ge k$ and compute the smaller of $90^\circ/m$ and $45^\circ/k$.

## Reproduce the grid experiment

Run [grid.py](experiments/grid.py) with Python 3. The two fixed direction intervals are closed. A grid of $m$ subdivisions has $(m+1)^2$ sample points. The smallest slope strictly above one is $m/(m-1)$ for $m\ge2$. Since $30/29<\tan(46^\circ)<29/28$, the first sampled point in the dark wedge occurs at resolution 30. The script checks all preceding positive resolutions and counts 126 misses at resolution 100.

## What the diagrams establish

The fan and diagonal split exhibit covers. The rings visualize the radial density qualitatively. The displaced sources in Figure 18 illustrate a limit. A proof that the small perturbations actually cover the entire square needs a uniform angular estimate, given in the [review of ACMGI-001](../01-square-illumination/notes/review.md).

The explanatory paper has no separate Lean build. Its formal dependencies are listed in the [main proof entry point](../01-square-illumination/lean/ACMGI.lean).
