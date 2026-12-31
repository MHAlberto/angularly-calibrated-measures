# Advanced proof review · ACMGI-001

[Manuscript](../paper.pdf) · [Source](../latex/paper.tex) · [Build evidence](axioms.txt)

The principal geometric result is the weighted bound. Two downstream questions require different arguments. Equality **in a configuration** is controlled by transition chords. Equality **of infima** also requires a compactness argument because distinct sources can collide in a limit.

## Checked by Lean

The [root module](../lean/ACMGI.lean) imports the proofs and prints their logical dependencies. Run `lake build` inside `lean`, then `lake env lean ACMGI.lean` to repeat the audit. The [recorded output](axioms.txt) uses only propositional extensionality, classical choice and quotient soundness.

All names below belong to the namespace `ACMGI`. Points are complex numbers and angles are in radians. A light includes its apex. A partition labels positive blocks whose sizes sum to the number of lamps. The equivalence in `HasPattern` allows arbitrary reordering while requiring different blocks to have distinct origins. An `IsLeast` statement includes a feasible witness. An equality involving `alphaFor` alone concerns an infimum.

| Scope | Declarations | Proof |
| --- | --- | --- |
| Weighted inequality and vertex localization | `weighted_bound`, `only_vertices` | [Rigidity](../lean/ACMGI/Rigidity.lean) |
| Common optimum and small cases | `square_optimum`, `one_light` through `four_lights` | [Optimum](../lean/ACMGI/Optimum.lean) |
| Equal groups at opposite vertices | `balanced_optimum` | [Opposite](../lean/ACMGI/Opposite.lean) |
| 5.5, including attainment | `two_origin_bound`, `two_origin_minimum`, `two_origin_optimum` | [TwoOrigins](../lean/ACMGI/TwoOrigins.lean) |
| 5.8, both directions, strict gap and nonattainment | `balanced_criterion`, `all_partitions`, `strict_gap`, `odd_gap`, `no_attainment` | [Criterion](../lean/ACMGI/Criterion.lean) |
| Arbitrary splits and reserved blocks | `split_upper`, `reserve_block` | [Loads](../lean/ACMGI/Loads.lean), [Shield](../lean/ACMGI/Shield.lean) |
| Polynomial characterization for every partition | `score_iff`, `alphaFor_formula` | [Algebraic](../lean/ACMGI/Algebraic.lean) |
| 5.10, universal threshold and endpoint selection | `universal_partition`, `finite_partition_formula` | [Proof scope](#theorem-510--one-rule-for-every-partition) |
| 5.9, including attainment | `four_visits`, `three_distinct_minimum`, `three_distinct_optimum` | [Visits](../lean/ACMGI/Visits.lean) |
| 5.11, inclusion–exclusion and a common finite catalogue | `count_identity`, `uniform_multiplicity_formula` | [Proof map](#theorem-511--multiplicity-formula) |
| Distinct sources, upper bound and limit | `distinct_upper`, `distinct_asymptotic` | [Distinct](../lean/ACMGI/Distinct.lean) |
| 6.1, both estimates | `radial_stability`, `euclidean_stability` | [Stability](../lean/ACMGI/Stability.lean) |
| Primal and dual attainment and equality | `total_minimum`, `dual_maximum`, `strong_duality` | [Duality](../lean/ACMGI/Duality.lean) |

### Proof routes and limits

The chord and ray integrals bound the mass of a sector by its aperture times the normalized distance factor. Summing over a cover and using that each factor is at most one yields the total bound. Equality forces every positive beam to have factor one. The corner fan reaches the bound for every positive number of lights. The intermediate density is scaled by π. Dividing the transported measure by π gives a calibrated measure of mass π/2. Subadditivity bounds any calibrated mass by any covering cost, so both extrema agree.

For a balanced partition, assign whole blocks to the two ends of a diagonal. Each point has a supplying lamp whose apex differs from that point. Widening the beams gives an open neighborhood of valid perturbations at each point. Compactness of the square gives one tolerance for all points. Separate the blocks along horizontal edges within this tolerance and let the widening tend to zero. For distinct sources use a fan of n lamps and one extra lamp aimed back at its apex. Multiplying the resulting upper bound by n+1 gives (π/2)(1+1/n), which tends to the universal lower bound.

**Remaining work.** The chord calculation does not establish signed Abel uniqueness. Vertex localization does not classify transitions or count all equality cases. The alternative proof of 5.5 bypasses the standalone angular lemma 5.4. Dual attainment leaves the structural properties of maximizers and the infinite-dimensional perturbation argument open in Lean. The incidence experiments remain separate.

## Analytical checks and revisions

* Section 3. For signed radial data the absolute iterated Abel integral is π times the integral of |F| over (0,y). This justifies Fubini. Differentiating twice is unnecessary since the first derivative of 2 arctan √y gives the required kernel. The chord calculation verifies existence.
* Section 5. A transition chord must share a segment with another vertex ray, hence lies on a diagonal. In the boundary-angle lemma the exit point may equal the second apex. Removing that single direction preserves angular measure. The collapse argument only needs sufficiently small positive δ.
* The incidence script reproduces all six rows. A nullity of five gives 32 binary solutions in a consistent system, of which eight have the required weight for n=2. The revised manuscript proves the parity formula by comparing adjacent cells.
* Section 6. The squared cutoff gives a globally C¹ perturbation supported in the closed half-radius disk. Its support can touch the circle. The proof only needs bounded derivatives away from the source locations. The dimension estimate for d ≥ 29 suffices without the undocumented symbolic computation at d=4.
* The weighted deficit gives the radial estimate by summation. The Euclidean factor two follows from 1−R/√2 ≥ (1−|x|)/4 on a normalized edge. The duality proof uses outer angular approximations and the absence of atoms at apices.

These checks are analytical. Historical attribution, AI disclosures and bibliographic priority have not been independently verified.

## Equality and transition chords

Suppose the total aperture is exactly $\pi/2$ and every aperture is positive. Each source must be a vertex. A ray from a vertex cuts the open disk for every direction strictly inside its inward quadrant. The two tangent endpoints have angular measure zero. Consequently no positive length of a sector's angular interval can lie outside that quadrant.

The disk has a strictly positive density. Equality in subadditivity therefore excludes an open overlap in the disk. Merge the closed intervals belonging to the same vertex. A genuine interior endpoint of this union defines a chord across which the supplying vertex changes. Points on the uncovered side approach every point of that chord. The finite union of sectors at the other vertices is closed and must contain the chord.

An interior point of another sector on the chord would force open overlap on the first side. In making this inference, one can discard the finitely many boundary rays of the first group, which have empty interior. Hence the chord lies in a finite union of boundary rays. A line different from the chord's supporting line intersects it at most once. At least one ray must be collinear with it. Only a diagonal can join two vertices through the open disk.

Two adjacent vertices would then supply half-disks meeting in an open quarter-disk. Opposite vertices must supply complementary halves. This proves the two geometric types. For even $n$ the two diagonals and two assignments of halves give four splits, in addition to four fans. For odd $n$ the halves would require a nonintegral number of lights.

## Two-origin formula

Theorem 5.5 proves a necessary disjunction even when individual apertures differ. If the totals at the two distinct origins are $A$ and $B$, then $A\ge90^\circ$ or $B\ge45^\circ$. The labels may be exchanged.

The important point is that the second group need not form a single sector. Delete the at most one missed ray from the first source that passes through the second. Every remaining missed segment avoids the second source and maps continuously to its direction circle. The segment is covered by the second group up to its endpoints by closedness. All images contain the common direction back to the first origin, so they fit in one connected component of the angular union. If $B<45^\circ$, this is a proper arc of length below $45^\circ$. Lemma 5.4 rules out that arc for a vertex first origin and for an open-edge first origin separately.

Lean uses a different argument. If the first group costs less than a right angle, every available inward quadrant contains a missed direction avoiding the second apex. The resulting segments reach two opposite sides. Otherwise choose one unreached side in each coordinate. The first apex belongs to the reachable set, so the quadrant pointing toward both chosen sides is available, a contradiction. Two such segments meet at the first apex. Their union is connected and avoids the second apex. Distance from one endpoint bearing takes every value up to the angular separation of the endpoints. Each second-group beam contributes an interval of length at most its aperture by the triangle inequality. The endpoints on opposite sides subtend at least a quarter of a straight angle, giving the required bound.

For equal apertures $a$ this gives $ma\ge90^\circ$ or $ka\ge45^\circ$. Full fans and diagonal splits attain the smaller threshold. The switch occurs at $m=2k$. The formula assumes that the two source positions can be chosen. A fixed pair need not realize the bound.

## Three distinct sources

Theorem 5.9 resolves the three-source question in the earlier draft. The previous review restricted the counting argument to vertex sources. That restriction was unnecessary. The circumcircle argument in Section 2 applies at any boundary point distinct from the two target vertices. For example, on the edge opposite a target side, the viewing angle is $\arctan t+\arctan(1-t)\ge45^\circ$ for $0\le t\le1$.

Count only pairs consisting of a light and a vertex different from its own origin. With apertures below $45^\circ$ each light contributes at most one pair. At a vertex occupied by a single lamp, an external beam must reach the vertex or the single lamp would have to cover a full quarter disk by itself. Consequently at least four pairs are necessary. Three lights cannot do this. Two opposite $45^\circ$ lights and any third distinct light of the same aperture attain the bound. The formal proof uses the opposite-side estimate for any pair of distinct target corners.

## Theorem 5.8 — Balanced partitions

**Necessary condition.** Label the blocks before passing to the limit. Their locations belong to a finite product of compact boundaries and the light axes belong to a finite product of circles. For a chosen subsequence the function

$$
g(z)=\max_i\left((z-p_i)\cdot u_i-\|z-p_i\|\cos(a/2)\right)
$$

is continuous in all parameters for every fixed $z$. The conditions $g(z)\ge0$ for all $z\in Q$ form an intersection of closed sets. Thus coverage survives the limit even at an apex. Distinctness of the source positions can fail.

If the limit is a diagonal split, each half takes exactly $n/2$ lights. A labelled block cannot divide between the endpoints. If the limit is a fan at the origin, every limiting direction is separated from the backward coordinate directions by at least a quarter turn. Eventually every off-origin source lies on an incident side and its beam misses the origin. For each fixed cover those finitely many closed sectors miss some neighborhood of the origin. The radius can depend on the cover. With at least two blocks, at most $n-1$ lights remain at the origin. Their angles must sum to at least $\pi/2$, contradicting convergence of the common aperture to $\pi/(2n)$.

**Sufficiency.** Put equal groups at opposite vertices and widen every sector by $\delta$ on each side. Let $r=\sqrt2\sin(\delta)/2$ and displace sources by less than $\varepsilon<r\sin\delta$. Outside the two radius-$r$ neighborhoods the angle change is bounded by $\arcsin(\varepsilon/r)<\delta$. For a point inside the neighborhood of the opposite corner, the vector from a displaced source differs from the old diagonal vector by at most $r+\varepsilon<\sqrt2\sin\delta$. Its new direction is within $\delta$ of the diagonal. This verifies both local shields with the same choice of $\varepsilon$. The two-light case uses the exact diagonal split.

| Partition | Half-sum test | Consequence |
| --- | --- | --- |
| $(3,3)$ | $3=3$ | Minimum $15^\circ$ |
| $(3,2,1)$ | $3=2+1$ | Infimum $15^\circ$ without attainment |
| $(4,1,1)$ | Neither 4 nor any subset of the ones can give 3 | Strict gap |
| $(1,1,1)$ | Odd total | Minimum $45^\circ$ by Theorem 5.9 |

### Lean proof of necessity

1. [Loads](../lean/ACMGI/Loads.lean) represents whole-block assignments by a function to a two-element set. Summing the sizes assigned to a pole gives the number of lamp indices in its fibre. A balanced assignment is equivalent to a subset with twice its weight equal to the total. The doubled identity avoids integer division for odd totals.
2. [Private](../lean/ACMGI/Private.lean) uses the open inscribed disk, which carries the full calibrated mass. Removing any lamp reduces the budget, so that lamp has a private point. A nonempty open overlap in the disk would have positive mass, contradicting equality.
3. [Crossing](../lean/ACMGI/Crossing.lean) fixes a vertex and considers rays through the disk. Away from the diagonal there are two open alternatives. Either some point on the ray escapes every other vertex or some point is interior to a beam based elsewhere. The alternatives exhaust the chord because only finitely many points lie on those other boundary rays. They are disjoint because dilation about the fixed vertex would carry an open patch supplied by that vertex into an open overlap.
4. [Diamond](../lean/ACMGI/Diamond.lean) parametrizes directions by the segment joining adjacent side midpoints. A private point and openness give a private direction off the diagonal. Connectedness propagates that alternative to a whole half of the segment. Closedness adds its endpoints, which subtend a quarter of a straight angle. Thus each occupied vertex in an optimal cover carries at least half the lamps.
5. [Limits](../lean/ACMGI/Limits.lean) extracts a single convergent subsequence of all labelled positions and axes. A missed point in the limit would eventually be missed by every lamp, contradicting coverage. Blocks persist even if different blocks merge.
6. [NoFan](../lean/ACMGI/NoFan.lean) rules out collapse to a single vertex. Each lamp must eventually cover its own fixed private point from the limiting cover. From any sufficiently close off-vertex origin the displacement to that point has nonpositive dot product with the displacement back to the vertex. A beam narrower than a right angle cannot reach both. The lamps exactly at the vertex must then cover a neighbourhood there and spend at least a right angle. At most $n-1$ lamps are available, a contradiction.
7. [Criterion](../lean/ACMGI/Criterion.lean) collects the blocks landing at one limiting vertex. Their total and its complement must each be at least half the lamps. This proves necessity. With three distinct occupied vertices the same count is impossible, proving nonattainment of the global value. The one-block case is included separately in `all_partitions`.

### All partitions

The [polynomial test](../lean/ACMGI/Algebraic.lean) uses a distinct boundary point per block and one unit axis per lamp. For displacement $v$ and axis $u$, require $v\cdot u\ge 0$ and $(v\cdot u)^2\ge c^2\|v\|^2$. At zero displacement the test is automatic. Otherwise it is equivalent to angular distance at most $\arccos c$ for $0\le c\le1$. A right angle is feasible in every family. Continuity along widths decreasing to the infimum now gives $\alpha_\lambda=2\arccos(\sup C_\lambda)$ for the set of feasible scores. This is an exact reformulation with real quantifiers. No quantifier elimination or numerical optimizer is assumed.

The [CSV](partitions.csv) lists all partitions through ten. Both endpoint columns are multiples of $\pi$. An equality sign gives the exact infimum. A less-than sign gives a strict lower bound and an inclusive upper bound. The subset column lists the smaller side of a best split. Its weight $K$ maximizes the smaller load. For a nontrivial partition the two bounds are $\pi/(4K)$ and $\pi/[2(n-m_r)]$, where $m_r$ is the smallest part. In the [split](../lean/ACMGI/Loads.lean) the surplus lamps repeat directions. In the [shielded fan](../lean/ACMGI/Shield.lean) all lamps in the smallest block aim back at the fan apex. In both cases widening permits the blocks to separate. The enumeration is a Python calculation using the proved formulas. Individual CSV rows have no separate Lean certificates.

## Theorem 5.10 — One rule for every partition

Given any list of positive multiplicities, the algorithm returns an algebraic number $b$ and a Boolean flag. The answer is $2\arccos b$ radians. The flag says whether some configuration with exactly those multiplicities attains it. The list enters only through the assignment of lamps to shared point variables. There is no branch on the number of origins, parity or the subset sums.

### Proof and verification boundary

1. [Universal](../lean/ACMGI/Universal.lean) converts the circular beam test into two linear inequalities in the target coordinates. The identity between squared norms, the dot product and the determinant proves the conversion. A dark point must violate one side of every beam strictly. Choosing one violation for each lamp gives $2^n$ possible lists. Each list can be tested independently.
2. [Projection](../lean/ACMGI/Projection.lean) eliminates a coordinate from simultaneous strict inequalities on the closed unit interval. A row of positive slope supplies a lower bound and a row of negative slope an upper bound. Check that each row is positive somewhere on the interval and every lower bound lies below every upper bound. The midpoint of the extreme bounds supplies a witness. Applying this twice gives `eliminate_square`. Its use in `finite_cover_test` eliminates the universal real point variable entirely.
3. The remaining formula `certified L c` is existential over real variables with finite Boolean conditions. It keeps the strict inequalities for distinct origins. The theorem `universal_partition` proves the cutoff, the exact aperture and the attainment test unconditionally for each partition of a positive integer.
4. **External theorem.** Effective real quantifier elimination produces a univariate sign formula. Use any correct procedure, for example [Collins and Hong (1991)](https://doi.org/10.1016/S0747-7171(08)80152-6). Split at all distinct interior real roots of the nonzero polynomials, adding 0 and 1. The truth value is constant between cuts. The formalization does not implement or verify this general elimination procedure.
5. [Selection](../lean/ACMGI/Selection.lean) takes the finite cuts and a proof of constancy on their open cells as `Chart L R`. The cutoff must be a cut because otherwise a single cell would contain scores on both sides with different truth values. The right endpoint of the last passing cell is the cutoff. The proof of `finite_partition_formula` tests the endpoint separately, so a collision at the limit cannot create a false claim of attainment.

This is an exact finite algorithm in the mathematical sense. Its intermediate polynomials can grow rapidly. The [catalogue](partitions.csv) uses the simpler bounds and exact special cases. It does not claim that general quantifier elimination has been run on those entries.

## Theorem 5.11 — Multiplicity formula

The article gives a weighted sum and a coefficient form. In the second form write $x^\lambda=\prod_j x_{m_j}$. Then $[x^\lambda]G_n$ is the cosine of the optimal half-aperture. The variables record block sizes, so a repeated part contributes a repeated factor. Two different partitions of the same total use exactly the same polynomial.

### Formal proof map

| Module | Mathematical argument |
| --- | --- |
| [Incidence](../lean/ACMGI/Incidence.lean) | Fix an injection of the block labels into the rows. The number of lists missing all tests in a subset is a product of powers because choices of columns are independent. Expanding inclusion–exclusion gives one for each covering list and zero otherwise. The result is positive precisely when a list exists. |
| [Alphabet](../lean/ACMGI/Alphabet.lean) | A forbidden subset consists of candidate lamps all missing a common point. Every failed list supplies such a subset by forgetting repetitions. Conversely containment in one witnesses failure. The finite sign test from Theorem 5.10 determines these subsets. If the placement alphabet supplies representatives for feasible configurations, a positive count is equivalent to feasibility. |
| [Combinatorial](../lean/ACMGI/Combinatorial.lean) | Feasibility is constant between adjacent cuts. The feasible intervals form an initial segment. Each contribution is the increment of the cut coordinate truncated at the threshold. Telescoping gives the threshold, independently of endpoint attainment. |
| [Uniform](../lean/ACMGI/Uniform.lean) | A labelled partition of $n$ has at most $n$ parts, each at most $n$. Encode it by a bounded length and a zero-padded vector. There are finitely many such partitions. Choose witnesses for all feasible types at each sample score, take the union of their lamps and order the joint cuts. One catalogue works for all types. |

### What the existence theorem supplies

The unconditional Lean declaration `ACMGI.uniform_multiplicity_formula` proves that a common finite catalogue exists for every positive size. The proof in Lean uses the unknown thresholds as cuts and classical choice for witnesses. It cannot be used to compute the thresholds. The weighted sum theorem `Catalogue.multiplicity_formula` applies to **any** valid catalogue.

The constructive argument in Lemma 5.12 is separate. It specifies the cuts using all integer polynomials under explicit bounds in $n$. At each level the next coefficient and Sylvester-minor bounds fit inside the preceding level. Sign-invariant cells therefore give the required placement witnesses. This construction uses no optimal apertures as inputs. It is proved mathematically, outside Lean. Its size makes it unsuitable for generating the table through ten.

The product polynomial follows by choosing at most one block per origin. Label assignments multiply each coefficient by the factorial of the number of blocks of each size. This coefficient identity is proved on paper. The [independent test](../experiments/test_counting.py) compares direct enumeration, the alternating sum and polynomial multiplication for all 256 binary tables with two origins, two directions and two targets, across seven multiplicity patterns. It also reproduces Figure 15. These are checks of the combinatorial identity, not numerical validation of the universal sampling bound.

An elementary identity involving only subset sums, the minimum part and integer arithmetic remains open. The discrepancy expression in the paper is an upper bound.

## Independent check of the non-radial example

The [exact script](../experiments/kernel.py) uses the nine monomials $U^i W^j$ with $i+2j\le4$, where $U=x^2+y^2$ and $W=x^2y^2$. After the common factor $B^{5/2}$ is removed, each even chord monomial contributes

$$
B^k\int_{-1}^1 v^{2k}(1-v^2)^2\,dv
=\frac{16B^k}{(2k+1)(2k+3)(2k+5)}.
$$

A coordinate of the midpoint is quadratic in the direction. Replacing a midpoint factor by a chord variable lowers the angular degree by one. Integrating an even power restores at most that many degrees through powers of $B$. The moment therefore has angular degree at most $2\cdot8+1=17$. Substituting the rational parametrization and clearing denominators gives degree at most 34. The script checks 35 distinct rational points with positive chord length. This is an exact polynomial identity test.

The matrix has rank eight and nullity one. In ascending weighted degree the primitive coefficient vector is

~~~text
42  -2067  24522  -30720  -58432  0  32032  0  0
~~~

The perturbation itself changes sign. Positivity is required of the **perturbed density**. The minimum radial density is $1/(2\pi)$, and the slack on rays meeting the support is at least one fourth of the distance to the nearest vertex. Normalize both the supremum and directional Lipschitz bounds before scaling. The finite calculation supplies one example. The infinite-dimensional conclusion uses the separate dimension argument of Theorem 6.4.

## Reproducibility and limits

From the article directory, run the following commands.

~~~sh
python -m unittest discover -s experiments -p "test_*.py"
python experiments/incidence.py
python experiments/kernel.py
python experiments/partitions.py --through 10 > notes/partitions.csv
(cd lean && lake build)
~~~

The incidence computation uses floating-point geometry before exact binary elimination. The chord script uses rational arithmetic throughout. Neither script constitutes a Lean proof. The project records a manual and AI-assisted review, without claiming external peer review.
