import ACMGI.Universal

/-! Read the optimum from a finite sign chart. A chart is data with an
explicit correctness condition. Construction of charts by real quantifier
elimination is the external, classical step of the article. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

variable {n : ℕ} {L : Partition n}

/-- An open cell between two successive cuts. -/
def consecutive (R : Finset ℝ) (l r : ℝ) : Prop :=
  l ∈ R ∧ r ∈ R ∧ l < r ∧ ∀ z ∈ R, z ∉ Ioo l r

/-- The projected formula must have constant truth on each open cell.
No assumption about the desired value or its attainment is included. -/
structure Chart (L : Partition n) (R : Finset ℝ) : Prop where
  zero : 0 ∈ R
  one : 1 ∈ R
  bounds : ∀ z ∈ R, z ∈ Icc (0:ℝ) 1
  constant : ∀ l r, consecutive R l r → ∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r,
    (certified L x ↔ certified L y)

/-- Test each cell at its midpoint and retain its right endpoint. -/
def selected (L : Partition n) (R : Finset ℝ) : Finset ℝ := by
  classical
  exact R.filter fun r => ∃ l ∈ R, consecutive R l r ∧ certified L ((l+r)/2)

theorem endpoint_rule (hn : 0 < n) {R : Finset ℝ} (h : Chart L R) :
    IsGreatest (↑(selected L R) : Set ℝ) (threshold L) := by
  classical
  obtain ⟨ht,hu,_,_,hc⟩ := universal_partition hn L
  let A := R.filter (fun x => x < threshold L)
  let B := R.filter (fun x => threshold L ≤ x)
  have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h.zero,ht⟩⟩
  have hb : B.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h.one,hu.le⟩⟩
  let l := A.max' ha
  let r := B.min' hb
  obtain ⟨hl,hlt⟩ := Finset.mem_filter.mp (show l ∈ A from Finset.max'_mem _ _)
  obtain ⟨hr,hrt⟩ := Finset.mem_filter.mp (show r ∈ B from Finset.min'_mem _ _)
  have had : consecutive R l r := by
    refine ⟨hl,hr,hlt.trans_le hrt,fun z hz hz' => ?_⟩
    rcases lt_or_ge z (threshold L) with e|e
    · exact hz'.1.not_ge (Finset.le_max' A z (Finset.mem_filter.mpr ⟨hz,e⟩))
    exact hz'.2.not_ge (Finset.min'_le B z (Finset.mem_filter.mpr ⟨hz,e⟩))
  have hx : (l+threshold L)/2 ∈ Ioo l r := by constructor <;> linarith
  have h0 := (h.bounds l hl).1
  have hp := (hc ((l+threshold L)/2) (by linarith) (by linarith)).mpr (by linarith)
  have he : r = threshold L := by
    refine le_antisymm (le_of_not_gt fun e => ?_) hrt
    have hy : (threshold L+r)/2 ∈ Ioo l r := by constructor <;> linarith
    have hy' := (h.constant l r had _ hx _ hy).mp hp
    linarith [(hc _ (by linarith) (by linarith)).mp hy']
  constructor
  · rw [← he]
    change r ∈ selected L R
    unfold selected
    exact Finset.mem_filter.mpr ⟨hr,l,hl,had,by rw [he]; exact hp⟩
  intro y hy
  change y ∈ selected L R at hy
  unfold selected at hy
  obtain ⟨_,u,_,hu',hm⟩ := Finset.mem_filter.mp hy
  by_contra! e
  have hut : threshold L ≤ u := by
    by_contra! g
    exact hu'.2.2.2 _ (he ▸ hr) ⟨g,e⟩
  have hlt' := hu'.2.2.1
  have hv := (hc ((u+y)/2) (by linarith) (by linarith)).mp hm
  linarith

/-- Uniform finite maximum and attainment rule for every positive size and
every partition, given a correct one-dimensional chart. -/
theorem finite_partition_formula (hn : 0 < n) {R : Finset ℝ} (h : Chart L R) :
    ∃ hne : (selected L R).Nonempty,
      alphaFor L = 2 * arccos ((selected L R).max' hne) ∧
      (alphaFor L ∈ feasibleFor L ↔ certified L ((selected L R).max' hne)) := by
  have ht := endpoint_rule hn h
  have hne : (selected L R).Nonempty := ⟨_,ht.1⟩
  have he : (selected L R).max' hne = threshold L :=
    le_antisymm (ht.2 (Finset.max'_mem _ _)) (Finset.le_max' _ _ ht.1)
  obtain ⟨_,_,ha,hb,_⟩ := universal_partition hn L
  exact ⟨hne,by rw [he]; exact ha,by rw [he]; exact hb⟩

end ACMGI
