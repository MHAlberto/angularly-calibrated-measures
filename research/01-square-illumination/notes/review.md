# Proof review · ACMGI-001

## Checked by Lean

The entry point [Iluminacion.lean](../lean/Iluminacion.lean) reports the dependencies of thirteen results. The proofs use the standard Lean principles of propositional extensionality, classical choice and quotient soundness.

| Claim | Declaration in Luz |
| --- | --- |
| Weighted lower bound and total aperture inequality | suma_ponderada, suma_angular |
| Positive lights in equality cases have vertex sources | solo_vertices |
| Lower bound for each partition and common optimum | cota_familia, minimo_particiones, conjetura |
| Opposite pair of equal multiplicities | optimo_doble |
| Small cases | uno, dos, tres, cuatro |

The formal density is scaled by π. The declaration clasificacion assigns configurations to multiplicity families. It does not prove the classification of optimal covers in Section 5.

## Analytical checks and revisions

* Section 3. For signed radial data the absolute iterated Abel integral is π times the integral of |F| over (0,y). This justifies Fubini. Differentiating twice is unnecessary since the first derivative of 2 arctan √y gives the required kernel. The chord calculation verifies existence.
* Section 5. A transition chord must share a segment with another vertex ray, hence lies on a diagonal. In the boundary-angle lemma the exit point may equal the second apex. Removing that single direction preserves angular measure. The collapse argument only needs sufficiently small positive δ.
* The incidence script reproduces all six rows. A nullity of five gives 32 binary solutions in a consistent system, of which eight have the required weight for n=2. The revised manuscript proves the parity formula by comparing adjacent cells.
* Section 6. The squared cutoff gives a globally C¹ perturbation supported in the closed half-radius disk. Its support can touch the circle. The proof only needs bounded derivatives away from the source locations. The dimension estimate for d ≥ 29 suffices without the undocumented symbolic computation at d=4.
* The weighted deficit gives the radial estimate by summation. The Euclidean factor two follows from 1−R/√2 ≥ (1−|x|)/4 on a normalized edge. The duality proof uses outer angular approximations and the absence of atoms at apices.

These checks are analytical. The new arguments in Sections 3, 5 and 6 have no complete Lean formalization here. Historical attribution, AI disclosures and bibliographic priority have not been independently verified.
