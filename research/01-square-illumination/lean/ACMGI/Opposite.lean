import ACMGI.Optimum

/-! The two triangles of a diagonal support equal fans at opposite vertices. -/

noncomputable section
open Real Set
namespace ACMGI

variable {k : ℕ}

def balancedPair (hk : 0 < k) : Partition (2*k) where
  r := 2
  m := fun _ => k
  positive := fun _ => hk
  sum_eq := by simp

def pole (j : Fin 2) : ℂ := if j = 0 then ⟨1,0⟩ else ⟨0,1⟩
def initial (j : Fin 2) : ℝ := if j = 0 then π/2 else -(π/2)

private lemma arg_bound {v : ℂ} {b : ℝ} (hv : v ≠ 0) (h : v.arg - b < π)
    (hc : v.im * cos b ≤ v.re * sin b) : v.arg ≤ b := by
  by_contra! ht
  have hp := mul_pos (norm_pos_iff.mpr hv) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht) h)
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg] at hp
  linarith

theorem triangles {z : ℂ} (hz : z ∈ Q) :
    ∃ j, z = pole j ∨ (z - pole j).arg ∈ Icc (initial j) (initial j + π/4) := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
  rcases le_total 1 (z.re + z.im) with h|h
  · refine ⟨0,?_⟩
    by_cases he : z = pole 0
    · exact Or.inl he
    have hv := sub_ne_zero.mpr he
    have hr : (z - pole 0).re = z.re - 1 := by simp [pole]
    have hi : (z - pole 0).im = z.im := by simp [pole]
    right
    change (z - pole 0).arg ∈ Icc (π/2) (π/2+π/4)
    constructor
    · apply le_of_not_gt
      rw [Complex.arg_lt_pi_div_two_iff]
      simp only [not_or]
      exact ⟨by linarith, by linarith,hv⟩
    · apply arg_bound hv
      · linarith [Complex.arg_le_pi (z - pole 0), pi_pos]
      · rw [show π/2+π/4 = π-π/4 by ring, cos_pi_sub, sin_pi_sub,
          cos_pi_div_four, sin_pi_div_four, hr, hi]
        nlinarith [mul_nonneg (show 0 ≤ z.re + z.im - 1 by linarith) (Real.sqrt_nonneg 2)]
  · refine ⟨1,?_⟩
    by_cases he : z = pole 1
    · exact Or.inl he
    have hv := sub_ne_zero.mpr he
    have hr : (z - pole 1).re = z.re := by simp [pole]
    have hi : (z - pole 1).im = z.im - 1 := by simp [pole]
    right
    change (z - pole 1).arg ∈ Icc (-(π/2)) (-(π/2)+π/4)
    constructor
    · exact Complex.neg_pi_div_two_le_arg_iff.mpr (.inl (by linarith))
    · apply arg_bound hv
      · have hu := Complex.arg_le_pi_div_two_iff.mpr (Or.inl (show 0 ≤ (z-pole 1).re by linarith))
        linarith [pi_pos]
      · rw [show -(π/2)+π/4 = -(π/4) by ring, cos_neg, sin_neg,
          cos_pi_div_four, sin_pi_div_four, hr, hi]
        nlinarith [mul_nonneg (show 0 ≤ 1 - (z.re + z.im) by linarith) (Real.sqrt_nonneg 2)]

lemma half (hk : 0 < k) : optimum (2*k) = optimum k / 2 := by
  unfold optimum
  push_cast
  field_simp


def splitLight (hk : 0 < k) (j : Fin 2) (i : Fin k) : Light where
  origin := pole j
  onBoundary := by unfold pole; split <;> simp [Q, boundary]
  start := initial j + i.val * optimum (2*k)
  start_range := by
    have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
    have hp := (optimum_bounds hk).1
    have hu := mul_lt_mul_of_pos_right hi hp
    rw [product_eq hk] at hu
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hp.le
    rw [half hk]
    unfold initial
    split <;> constructor <;> linarith [pi_pos]

theorem split_cover (hk : 0 < k) {z : ℂ} (hz : z ∈ Q) :
    ∃ j i, z ∈ region (splitLight hk j i) (optimum (2*k)) := by
  obtain ⟨j,hj|hj⟩ := triangles hz
  · exact ⟨j,⟨0,hk⟩,hz,Or.inl hj⟩
  · let t := (z-pole j).arg
    obtain ⟨i,hi⟩ := subdivision hk (t := 2*(t - initial j))
      ⟨by unfold t; linarith [hj.1], by unfold t; linarith [hj.2]⟩
    refine ⟨j,i,hz,Or.inr (Or.inl ?_)⟩
    change t ∈ Icc (initial j + i.val * optimum (2*k)) (min π
      (initial j + i.val * optimum (2*k) + optimum (2*k)))
    rw [half hk]
    exact ⟨by linarith [hi.1], le_min (Complex.arg_le_pi _) (by linarith [hi.2])⟩

theorem balanced_optimum (hk : 0 < k) : alphaFor (balancedPair hk) = optimum (2*k) := by
  have hn : 0 < 2*k := by omega
  let e : Indices (balancedPair hk) ≃ Fin (2*k) := Fintype.equivFinOfCardEq (index_count _)
  let F := fun i => splitLight hk (e.symm i).1 (e.symm i).2
  have hf : HasPattern (balancedPair hk) F := by
    refine ⟨e,fun i j => ?_⟩
    simp only [F,e.symm_apply_apply]
    change pole i.1 = pole j.1 ↔ i.1 = j.1
    have inj : Function.Injective pole := by
      intro x y he
      have hr := congrArg Complex.re he
      unfold pole at hr
      split_ifs at hr <;> first | contradiction | omega | norm_num at hr
    exact inj.eq_iff
  have ha := optimum_bounds hn
  refine le_antisymm (csInf_le (s := feasibleFor (balancedPair hk)) ⟨0, fun _ h => h.1⟩ ?_)
    (pattern_lower hn _)
  refine ⟨ha.1.le,by linarith [ha.2, pi_pos],F,hf,?_⟩
  intro z hz
  obtain ⟨j,i,h⟩ := split_cover hk hz
  obtain ⟨x,hx⟩ := e.symm.surjective ⟨j,i⟩
  refine ⟨x,?_⟩
  unfold F
  rw [hx]
  exact h

end ACMGI
