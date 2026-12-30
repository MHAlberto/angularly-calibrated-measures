import ACMGI.Families

/-! A fan at one vertex realizes the global lower bound. -/

noncomputable section
open Real Set
namespace ACMGI
variable {n : ℕ}

def single (hn : 0 < n) : Partition n where
  r := 1
  m := fun _ => n
  positive := fun _ => hn
  sum_eq := by simp

theorem product_eq (hn : 0 < n) : (n : ℝ) * optimum n = π/2 := by
  unfold optimum
  field_simp

theorem optimum_bounds (hn : 0 < n) : optimum n ∈ Ioc 0 (π/2) := by
  have hp : 0 < optimum n := by unfold optimum; positivity
  have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hp, by nlinarith [product_eq hn]⟩

theorem subdivision (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    ∃ i : Fin n, t ∈ Icc (i.val * optimum n) (i.val * optimum n + optimum n) := by
  classical
  have he : ∃ k : ℕ, t ≤ (k : ℝ) * optimum n + optimum n := by
    refine ⟨n-1, ?_⟩
    rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
    linarith [ht.2, product_eq hn]
  have hm : Nat.find he < n := by
    have ht' : t ≤ ((n-1 : ℕ) : ℝ) * optimum n + optimum n := by
      rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
      linarith [ht.2, product_eq hn]
    exact (Nat.find_min' he ht').trans_lt (by omega)
  refine ⟨⟨Nat.find he, hm⟩,?_,Nat.find_spec he⟩
  change (Nat.find he : ℝ) * optimum n ≤ t
  by_cases h : Nat.find he = 0
  · simpa [h] using ht.1
  · have h' := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.find he), Nat.cast_one] at h'
    linarith

def fan (i : Fin n) : Light where
  origin := 0
  onBoundary := by simp [boundary,Q]
  start := i.val * optimum n
  start_range := by
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt i.isLt
    have h := (optimum_bounds hn).1
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) h.le,pi_pos],
      by nlinarith [product_eq hn, pi_pos]⟩

theorem fan_feasible (hn : 0 < n) : optimum n ∈ feasibleFor (single hn) := by
  have ha := optimum_bounds hn
  refine ⟨ha.1.le, by linarith [ha.2,pi_pos], fan, ?_, ?_⟩
  · refine ⟨Fintype.equivFinOfCardEq (index_count (single hn)), fun i j => ?_⟩
    exact ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => rfl⟩
  · intro z hz
    obtain ⟨i,hi⟩ := subdivision hn (quadrant hz)
    refine ⟨i,hz,Or.inr (Or.inl ?_)⟩
    change (z-0).arg ∈ Icc _ _
    rw [sub_zero]
    exact ⟨hi.1, le_min (Complex.arg_le_pi z) hi.2⟩

theorem single_minimum (hn : 0 < n) :
    IsLeast (feasibleFor (single hn)) (optimum n) := by
  refine ⟨fan_feasible hn,?_⟩
  rintro a ⟨ha,ha',F,_,hF⟩
  exact common_lower hn ⟨ha,ha',F,hF⟩

theorem global_minimum (hn : 0 < n) : IsLeast (feasible n) (optimum n) := by
  refine ⟨?_,fun _ h => common_lower hn h⟩
  rw [union_patterns]
  exact mem_iUnion.mpr ⟨single hn,fan_feasible hn⟩

theorem compare_patterns (hn : 0 < n) (L : Partition n) :
    alphaFor (single hn) ≤ alphaFor L := by
  rw [alphaFor, (single_minimum hn).csInf_eq]
  exact pattern_lower hn L

theorem patterns_minimum (hn : 0 < n) :
    IsLeast (range (alphaFor (n := n))) (alpha n) := by
  have he : alpha n = alphaFor (single hn) :=
    (global_minimum hn).csInf_eq.trans (single_minimum hn).csInf_eq.symm
  rw [he]
  refine ⟨mem_range_self _, ?_⟩
  rintro _ ⟨L,rfl⟩
  exact compare_patterns hn L

theorem square_optimum (hn : 0 < n) :
    alpha n = π / (2 * (n : ℝ)) ∧
    alphaFor (single hn) = π / (2 * (n : ℝ)) ∧
    ∀ L : Partition n, π / (2 * (n : ℝ)) ≤ alphaFor L :=
  ⟨(global_minimum hn).csInf_eq, (single_minimum hn).csInf_eq, pattern_lower hn⟩

theorem one_light : alpha 1 = π/2 := by simpa using (square_optimum (n := 1) (by decide)).1
theorem two_lights : alpha 2 = π/4 := by convert (square_optimum (n := 2) (by decide)).1 using 1; norm_num
theorem three_lights : alpha 3 = π/6 := by convert (square_optimum (n := 3) (by decide)).1 using 1; norm_num
theorem four_lights : alpha 4 = π/8 := by convert (square_optimum (n := 4) (by decide)).1 using 1; norm_num

end ACMGI
