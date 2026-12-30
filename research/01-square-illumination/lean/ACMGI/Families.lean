import ACMGI.Square

/-! Label coincident sources by integer partitions and compare infima. -/

noncomputable section
open Real Set
namespace ACMGI

/-- Labelled blocks describe distinct locations. No ordering is imposed. -/
structure Partition (n : ℕ) where
  r : ℕ
  m : Fin r → ℕ
  positive : ∀ i, 0 < m i
  sum_eq : ∑ i, m i = n

variable {n : ℕ}

abbrev Indices (L : Partition n) := (j : Fin L.r) × Fin (L.m j)

def HasPattern (L : Partition n) (F : Fin n → Light) : Prop :=
  ∃ e : Indices L ≃ Fin n, ∀ i j : Indices L,
    (F (e i)).origin = (F (e j)).origin ↔ i.1 = j.1

theorem index_count (L : Partition n) : Fintype.card (Indices L) = n := by
  simp [Indices, Fintype.card_sigma, L.sum_eq]

theorem pattern_exists (F : Fin n → Light) : ∃ L : Partition n, HasPattern L F := by
  classical
  let p := fun i => (F i).origin
  let e := Fintype.equivFin (range p)
  let g := e ∘ rangeFactorization p
  have onto : Function.Surjective g := e.surjective.comp rangeFactorization_surjective
  let T := fun j => {i // g i = j}
  let m := fun j => Fintype.card (T j)
  have pos : ∀ j, 0 < m j := by
    intro j
    obtain ⟨i,hi⟩ := onto j
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  have total : ∑ j, m j = n := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
    rw [Fintype.card_sigma, Fintype.card_fin] at h
    exact h
  let L : Partition n := ⟨_,m,pos,total⟩
  let b : Indices L ≃ Fin n :=
    (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin (T j)).symm)).trans
      (Equiv.sigmaFiberEquiv g)
  have hb (i : Indices L) : g (b i) = i.1 := ((Fintype.equivFin (T i.1)).symm i.2).property
  refine ⟨L,b,fun i j => ?_⟩
  rw [← hb i, ← hb j]
  change p (b i) = p (b j) ↔ e _ = e _
  rw [e.injective.eq_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def feasible (n : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ a ≤ 2*π ∧ ∃ F : Fin n → Light, Covers F (fun _ => a)}

def feasibleFor (L : Partition n) : Set ℝ :=
  {a | 0 ≤ a ∧ a ≤ 2*π ∧ ∃ F : Fin n → Light, HasPattern L F ∧ Covers F (fun _ => a)}

def alpha (n : ℕ) := sInf (feasible n)
def alphaFor (L : Partition n) := sInf (feasibleFor L)
def optimum (n : ℕ) : ℝ := π / (2 * (n : ℝ))

theorem union_patterns (n : ℕ) : feasible n = ⋃ L : Partition n, feasibleFor L := by
  apply Set.ext
  intro a
  rw [mem_iUnion]
  constructor
  · rintro ⟨h,h',F,hF⟩
    obtain ⟨L,hL⟩ := pattern_exists F
    exact ⟨L,h,h',F,hL,hF⟩
  · rintro ⟨L,h,h',F,_,hF⟩
    exact ⟨h,h',F,hF⟩

theorem common_lower (hn : 0 < n) {a : ℝ} (ha : a ∈ feasible n) : optimum n ≤ a := by
  obtain ⟨ha,_,F,hF⟩ := ha
  have h := total_angle_bound (fun _ => ha) hF
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold optimum
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem quadrant {z : ℂ} (hz : z ∈ Q) : z.arg ∈ Icc 0 (π/2) :=
  ⟨Complex.arg_nonneg_iff.mpr hz.2.1, Complex.arg_le_pi_div_two_iff.mpr (.inl hz.1.1)⟩

/-- Distinct points on the baseLight, starting at zero. -/
def baseLight {r : ℕ} (i : Fin r) : Light where
  origin := ⟨(i.val : ℝ) / r,0⟩
  onBoundary := by
    have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    refine ⟨⟨⟨by dsimp; positivity, ?_⟩,le_rfl, zero_le_one⟩, .inr (.inr (.inl rfl))⟩
    dsimp
    rw [div_le_iff₀ hr, one_mul]
    exact_mod_cast i.isLt.le
  start := 0
  start_range := ⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩

theorem feasible_right_angle (hn : 0 < n) (L : Partition n) : π/2 ∈ feasibleFor L := by
  let e : Indices L ≃ Fin n := Fintype.equivFinOfCardEq (index_count L)
  let F := fun i => baseLight (e.symm i).1
  have hr : 0 < L.r := (Nat.zero_le _).trans_lt (e.symm ⟨0,hn⟩).1.isLt
  refine ⟨by positivity, by linarith [pi_pos], F, ⟨e,?_⟩,?_⟩
  · intro i j
    simp only [F, e.symm_apply_apply]
    constructor
    · intro h
      have hh := congrArg Complex.re h
      change (i.1.val : ℝ) / L.r = (j.1.val : ℝ) / L.r at hh
      have hh' := (div_left_inj' (by positivity : (L.r : ℝ) ≠ 0)).mp hh
      exact Fin.ext (by exact_mod_cast hh')
    · intro h
      rw [h]
  · intro z hz
    let i : Indices L := ⟨⟨0,hr⟩,⟨0,L.positive _⟩⟩
    refine ⟨e i,hz,Or.inr ?_⟩
    have h0 : (F (e i)).origin = 0 := by
      simp only [F,e.symm_apply_apply]
      apply Complex.ext <;> simp [baseLight,i]
    rw [h0, sub_zero]
    left
    change z.arg ∈ Icc 0 (min π (0+π/2))
    rw [zero_add, min_eq_right (by linarith [pi_pos])]
    exact quadrant hz

theorem pattern_lower (hn : 0 < n) (L : Partition n) : optimum n ≤ alphaFor L := by
  apply le_csInf ⟨_,feasible_right_angle hn L⟩
  rintro a ⟨ha,ha',F,_,hF⟩
  exact common_lower hn ⟨ha,ha',F,hF⟩

theorem pattern_bounds (hn : 0 < n) (L : Partition n) :
    alphaFor L ∈ Icc (optimum n) (π/2) := by
  exact ⟨pattern_lower hn L, csInf_le ⟨0,fun _ h => h.1⟩ (feasible_right_angle hn L)⟩

end ACMGI
