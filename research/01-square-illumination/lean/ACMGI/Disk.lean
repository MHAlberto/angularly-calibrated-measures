import ACMGI.Ray
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Translate polar coordinates to a source and calibrate rays from a corner. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace ACMGI

def radiusSq (p : ℂ) := p.re^2 + p.im^2
def density (p : ℂ) := weight (1 - radiusSq p)
def vector (r t : ℝ) : ℂ := r * (↑(cos t) + ↑(sin t) * Complex.I)
def foot (p : ℂ) (t : ℝ) := -(p.re*cos t + p.im*sin t)
def parameter (p : ℂ) (t : ℝ) := 1 - radiusSq p + foot p t ^ 2

@[fun_prop] lemma density_measurable : Measurable density := by
  unfold density radiusSq
  fun_prop

theorem polar_formula (p : ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ t in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * f (p + vector r t) := by
  rw [← lintegral_add_left_eq_self f p, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
  change (∫⁻ x : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
    ENNReal.ofReal x.1 * f (p + vector x.1 x.2)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm']
  unfold vector
  fun_prop

theorem on_line (p : ℂ) (r t : ℝ) :
    density (p + vector r t) = weight (parameter p t - (r - foot p t)^2) := by
  unfold density parameter foot vector radiusSq
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linarith [congrArg (fun x : ℝ => r^2*x) (sin_sq_add_cos_sq t)]

theorem ray_mass (p : ℂ) (t : ℝ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * density (p + vector r t)) =
    ray (foot p t) (parameter p t) := by
  simp only [on_line, ray]

def corner : ℂ := ⟨-1,-1⟩

theorem from_corner {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    ray (foot corner t) (parameter corner t) = ENNReal.ofReal π := by
  have h₁ := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have h₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  apply vertex_ray
  · simp only [parameter, radiusSq, foot, corner]
    nlinarith [sin_sq_add_cos_sq t, mul_pos h₁ h₂]
  · simp only [foot, corner]
    linarith
  · unfold parameter radiusSq corner
    dsimp
    ring

theorem total_mass_lower :
    ENNReal.ofReal π * ENNReal.ofReal (π/2) ≤ ∫⁻ z, density z := by
  rw [polar_formula corner density_measurable]
  simp_rw [ray_mass]
  have hi : Ioo 0 (π/2) ⊆ Ioo (-π) π := fun t h =>
    ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩
  refine le_trans ?_ (lintegral_mono_set hi)
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (g := fun _ => ENNReal.ofReal π) (fun _ ht => from_corner ht),
    setLIntegral_const, Real.volume_Ioo, sub_zero]

end ACMGI
