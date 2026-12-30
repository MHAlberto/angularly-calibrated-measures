import ACMGI.Chord

/-! Pair opposite offsets on a chord to remove the odd first moment. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace ACMGI

/-- Angular mass along a ray whose perpendicular foot has parameter s. -/
def ray (s c : ℝ) := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * weight (c-(r-s)^2)

theorem moment {s c : ℝ} (h : c ≤ s^2) :
    ray s c = ENNReal.ofReal s * ∫⁻ x : ℝ, weight (c-x^2) := by
  let f := fun r : ℝ => ENNReal.ofReal r * weight (c-(r-s)^2)
  have h1 : ray s c = ∫⁻ x, f (s+x) := by
    rw [lintegral_add_left_eq_self]
    unfold ray
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr]
    rw [indicator_of_notMem hr]
    simp [f, ENNReal.ofReal_of_nonpos (le_of_not_gt hr)]
  rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (ENNReal.mul_right_inj (a := 2) (by norm_num) (by norm_num)).mp
  rw [two_mul, two_mul]
  have hm : Measurable fun x : ℝ => f (s+x) := by unfold f; fun_prop
  have hn : Measurable fun x : ℝ => ENNReal.ofReal s * weight (c-x^2) := by fun_prop
  have he := lintegral_neg_eq_self (μ := volume) (fun x : ℝ => f (s+x))
  conv_lhs => rhs; rw [← he]
  rw [← lintegral_add_left hm, ← lintegral_add_left hn]
  apply lintegral_congr
  intro x
  simp only [f, add_sub_cancel_left, neg_sq, ← add_mul]
  by_cases hx : x^2 < c
  · congr 1
    rcases le_total 0 s with hs | hs
    · have a : 0 ≤ s+x := by nlinarith
      have b : 0 ≤ s + -x := by nlinarith
      rw [← ENNReal.ofReal_add a b, ← ENNReal.ofReal_add hs hs]
      ring_nf
    · have a : s+x ≤ 0 := by nlinarith
      have b : s + -x ≤ 0 := by nlinarith
      simp only [ENNReal.ofReal_of_nonpos a, ENNReal.ofReal_of_nonpos b,
        ENNReal.ofReal_of_nonpos hs]
  · rw [weight_zero (sub_nonpos.mpr (le_of_not_gt hx)), mul_zero, mul_zero]

theorem ray_bound {s c : ℝ} (h : c ≤ s^2) (h' : s^2 ≤ 1+c) :
    ray s c ≤ ENNReal.ofReal π := by
  rw [moment h]
  by_cases hc : 0 < c
  · rw [← chord_integral hc]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (le_trans (le_abs_self s) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h'))) (zero_le _)
  · have hz : ∀ x : ℝ, weight (c-x^2) = 0 := fun x => weight_zero (by nlinarith)
    simp [hz]

theorem vertex_ray {s c : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (he : s^2 = 1+c) :
    ray s c = ENNReal.ofReal π := by
  rw [moment (show c ≤ s^2 by linarith), ← chord_integral hc, ← he, Real.sqrt_sq hs]

end ACMGI
