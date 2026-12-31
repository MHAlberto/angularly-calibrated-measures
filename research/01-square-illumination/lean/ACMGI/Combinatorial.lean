import ACMGI.Alphabet

/-! The weighted inclusion-exclusion formula. The same finite data are used
for *all* partitions of n. The two sampling properties are explicit inputs
to this theorem. Neither property refers to a desired numerical answer. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

open scoped Classical

structure Catalogue where
  size : ℕ
  cut : ℕ → ℝ
  first : cut 0 = 0
  last : cut size = 1
  ordered : ∀ i < size, cut i < cut (i+1)
  bounds : ∀ i ≤ size, cut i ∈ Icc 0 1
  alphabet : ℕ → Alphabet

namespace Catalogue

variable (D : Catalogue) {n : ℕ}

def mid (i : ℕ) := (D.cut i + D.cut (i+1))/2

/-- The cells are common to all partitions, including one-block families. -/
structure Valid (n : ℕ) : Prop where
  stable : ∀ (L : Partition n) i, i < D.size →
    ∀ x ∈ Ioo (D.cut i) (D.cut (i+1)), ∀ y ∈ Ioo (D.cut i) (D.cut (i+1)),
      (certified L x ↔ certified L y)
  samples : ∀ (L : Partition n) i, i < D.size → (D.alphabet i).CompleteAt L (D.mid i)

/-- A finite weighted sum with integer counts inside the sign tests. -/
def sumFor (L : Partition n) : ℝ :=
  ∑ i ∈ Finset.range D.size, if 0 < (D.alphabet i).count L (D.mid i) then
    D.cut (i+1) - D.cut i else 0

lemma cell_value (hn : 0 < n) (hd : D.Valid n) (L : Partition n) {i : ℕ} (hi : i < D.size) :
    (if 0 < (D.alphabet i).count L (D.mid i) then D.cut (i+1) - D.cut i else 0) =
    min (D.cut (i+1)) (threshold L) - min (D.cut i) (threshold L) := by
  obtain ⟨_,_,_,_,hc⟩ := universal_partition hn L
  have hx := D.ordered i hi
  have hl := (D.bounds i hi.le).1
  have hr := (D.bounds (i+1) hi).2
  have hm : D.mid i ∈ Ioo (D.cut i) (D.cut (i+1)) := by
    unfold mid
    constructor <;> linarith
  have hb : D.mid i ∈ Icc 0 1 := ⟨hl.trans hm.1.le,hm.2.le.trans hr⟩
  have he := (D.alphabet i).count_iff hn hb (hd.samples L i hi)
  by_cases hp : 0 < (D.alphabet i).count L (D.mid i)
  · have hu : D.cut (i+1) ≤ threshold L := by
      by_contra! ht
      obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx ht)
      obtain ⟨hy₁,hy₂⟩ := max_lt_iff.mp hy
      have ha := (hd.stable L i hi _ hm y ⟨hy₁,hy'⟩).mp (he.mp hp)
      exact hy₂.not_ge ((hc y (hl.trans hy₁.le) hy₂.ne').mp ha).le
    rw [if_pos hp,min_eq_left hu,min_eq_left (hx.le.trans hu)]
  have hu : threshold L ≤ D.cut i := by
    by_contra! ht
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx ht)
    obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy'
    have ha := (hc y (hl.trans hy.le) hy₂.ne).mpr hy₂
    exact hp (he.mpr ((hd.stable L i hi _ hm y ⟨hy,hy₁⟩).mpr ha))
  rw [if_neg hp,min_eq_right (hu.trans hx.le),min_eq_right hu,sub_self]

theorem sum_eq_threshold (hn : 0 < n) (hd : D.Valid n) (L : Partition n) :
    D.sumFor L = threshold L := by
  let g := fun i => min (D.cut i) (threshold L)
  have ht (k : ℕ) : (∑ i ∈ Finset.range k, (g (i+1)-g i)) = g k-g 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  obtain ⟨h₀,h₁,_⟩ := universal_partition hn L
  refine Eq.trans (Finset.sum_congr rfl (fun i hi => D.cell_value hn hd L
    (Finset.mem_range.mp hi))) ?_
  rw [ht D.size]
  simp only [g,D.first,D.last,min_eq_left h₀.le,min_eq_right h₁.le,sub_zero]

/-- All dependence on a partition is through the multiplicity exponents
and the choice of distinct rows for its labelled blocks. -/
theorem multiplicity_formula (hn : 0 < n) (hd : D.Valid n) (L : Partition n) :
    alphaFor L = 2 * arccos (D.sumFor L) := by
  rw [D.sum_eq_threshold hn hd L]
  exact (universal_partition hn L).2.2.1

end Catalogue
end ACMGI
