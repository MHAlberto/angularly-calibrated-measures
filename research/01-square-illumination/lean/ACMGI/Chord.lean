import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radial weight and the exact chord integral via a change of variable. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace ACMGI

/-- Density in terms of the radial deficit. It vanishes outside the open disk. -/
def weight (d : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((√d * (1 + d))⁻¹)

lemma weight_zero {d : ℝ} (h : d ≤ 0) : weight d = 0 := by
  simp [weight, Real.sqrt_eq_zero_of_nonpos h]

@[fun_prop] lemma weight_measurable : Measurable weight := by
  unfold weight
  fun_prop

private def substitution (c x : ℝ) := x / (√(1+c) * √(c-x^2))

private lemma substitution_image {c : ℝ} (hc : 0 < c) :
    substitution c '' {x | x^2 < c} = univ := by
  apply eq_univ_of_forall
  intro y
  let u := y * √(1+c)
  let b := √(c / (1+u^2))
  have hb : 0 < b := by unfold b; positivity
  have hs : c - (u*b)^2 = b^2 := by
    rw [mul_pow, show b^2 = c / (1+u^2) from Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨u*b, show (u*b)^2 < c by nlinarith, ?_⟩
  unfold substitution
  rw [hs, Real.sqrt_sq hb.le]
  unfold u
  field_simp

private lemma substitution_injective {c : ℝ} (hc : 0 < c) :
    InjOn (substitution c) {x | x^2 < c} := by
  intro x hx y hy h
  change x^2 < c at hx
  change y^2 < c at hy
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  unfold substitution at h
  have he := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have hs := congrArg (fun a : ℝ => a^2) he
  simp only [mul_pow, Real.sq_sqrt hx'.le, Real.sq_sqrt hy'.le,
    Real.sq_sqrt (show 0 ≤ 1+c by linarith)] at hs
  have hxy : x^2 = y^2 := by
    apply mul_left_cancel₀ (show (1+c)*c ≠ 0 by positivity)
    linarith
  rw [hxy] at he
  exact mul_right_cancel₀ (by positivity) he

private def jac (c x : ℝ) := c / (√(1+c) * √(c-x^2)^3)

private lemma derivative {c x : ℝ} (hc : 0 < c) (hx : x^2 < c) :
    HasDerivAt (substitution c) (jac c x) x := by
  have hd := sub_pos.mpr hx
  have h := (((hasDerivAt_id' x).pow 2).const_sub c).sqrt hd.ne'
  have he := (hasDerivAt_id' x).div (h.const_mul (√(1+c))) (by dsimp; positivity)
  unfold substitution jac
  convert he using 1
  dsimp
  field_simp
  nlinarith [Real.sq_sqrt hd.le]

private lemma transform {c x : ℝ} (hc : 0 < c) (hx : x^2 < c) :
    ENNReal.ofReal |jac c x| * ENNReal.ofReal (1 + (substitution c x)^2)⁻¹ =
    ENNReal.ofReal √(1+c) * weight (c-x^2) := by
  have hd := sub_pos.mpr hx
  unfold jac substitution weight
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity)]
  have hd' : 0 < 1 + (c-x^2) := by linarith
  field_simp
  simp only [Real.sq_sqrt hd.le, Real.sq_sqrt (show 0 ≤ 1+c by positivity)]
  ring

/-- Transverse integral scaled by the square root of one plus c. -/
theorem chord_integral {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal √(1+c) * (∫⁻ x : ℝ, weight (c-x^2)) = ENNReal.ofReal π := by
  let D : Set ℝ := {x | x^2 < c}
  have hm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := substitution c) (f' := jac c)
    hm (fun _ hx => (derivative hc hx).hasDerivWithinAt) (substitution_injective hc)
    (fun y => ENNReal.ofReal (1+y^2)⁻¹)
  rw [show substitution c '' D = univ from substitution_image hc, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun x => by positivity), integral_univ_inv_one_add_sq] at h
  rw [h, ← lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ => weight (c-x^2)),
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact (transform hc hx).symm
  · rw [indicator_of_notMem hx, weight_zero (sub_nonpos.mpr (le_of_not_gt hx)), mul_zero]

end ACMGI
