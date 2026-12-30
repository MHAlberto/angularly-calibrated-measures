import Iluminacion.Cuerda

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace Luz

/-- Masa angular de un rayo con pie de perpendicular en parámetro s. -/
def rayo (s c : ℝ) := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * peso (c-(r-s)^2)

theorem momento {s c : ℝ} (h : c ≤ s^2) :
    rayo s c = ENNReal.ofReal s * ∫⁻ x : ℝ, peso (c-x^2) := by
  let f := fun r : ℝ => ENNReal.ofReal r * peso (c-(r-s)^2)
  have h1 : rayo s c = ∫⁻ x, f (s+x) := by
    rw [lintegral_add_left_eq_self]
    unfold rayo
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
  have hn : Measurable fun x : ℝ => ENNReal.ofReal s * peso (c-x^2) := by fun_prop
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
  · rw [peso_cero (sub_nonpos.mpr (le_of_not_gt hx)), mul_zero, mul_zero]

theorem cota_rayo {s c : ℝ} (h : c ≤ s^2) (h' : s^2 ≤ 1+c) :
    rayo s c ≤ ENNReal.ofReal π := by
  rw [momento h]
  by_cases hc : 0 < c
  · rw [← cuerda hc]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (le_trans (le_abs_self s) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h'))) (zero_le _)
  · have hz : ∀ x : ℝ, peso (c-x^2) = 0 := fun x => peso_cero (by nlinarith)
    simp [hz]

theorem rayo_vertice {s c : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (he : s^2 = 1+c) :
    rayo s c = ENNReal.ofReal π := by
  rw [momento (show c ≤ s^2 by linarith), ← cuerda hc, ← he, Real.sqrt_sq hs]

end Luz


