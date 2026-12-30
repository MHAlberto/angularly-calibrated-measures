import Iluminacion.Rayo
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace Luz

def radio2 (p : ℂ) := p.re^2 + p.im^2
def densidad (p : ℂ) := peso (1 - radio2 p)
def vector (r t : ℝ) : ℂ := r * (↑(cos t) + ↑(sin t) * Complex.I)
def pie (p : ℂ) (t : ℝ) := -(p.re*cos t + p.im*sin t)
def parametro (p : ℂ) (t : ℝ) := 1 - radio2 p + pie p t ^ 2

@[fun_prop] lemma densidad_medible : Measurable densidad := by
  unfold densidad radio2
  fun_prop

theorem polares (p : ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ t in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * f (p + vector r t) := by
  rw [← lintegral_add_left_eq_self f p, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
  change (∫⁻ x : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
    ENNReal.ofReal x.1 * f (p + vector x.1 x.2)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm']
  unfold vector
  fun_prop

theorem sobre_recta (p : ℂ) (r t : ℝ) :
    densidad (p + vector r t) = peso (parametro p t - (r - pie p t)^2) := by
  unfold densidad parametro pie vector radio2
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linarith [congrArg (fun x : ℝ => r^2*x) (sin_sq_add_cos_sq t)]

theorem masa_rayo (p : ℂ) (t : ℝ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * densidad (p + vector r t)) =
    rayo (pie p t) (parametro p t) := by
  simp only [sobre_recta, rayo]

def esquina : ℂ := ⟨-1,-1⟩

theorem desde_esquina {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    rayo (pie esquina t) (parametro esquina t) = ENNReal.ofReal π := by
  have h₁ := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have h₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  apply rayo_vertice
  · simp only [parametro, radio2, pie, esquina]
    nlinarith [sin_sq_add_cos_sq t, mul_pos h₁ h₂]
  · simp only [pie, esquina]
    linarith
  · unfold parametro radio2 esquina
    dsimp
    ring

theorem masa_total :
    ENNReal.ofReal π * ENNReal.ofReal (π/2) ≤ ∫⁻ z, densidad z := by
  rw [polares esquina densidad_medible]
  simp_rw [masa_rayo]
  have hi : Ioo 0 (π/2) ⊆ Ioo (-π) π := fun t h =>
    ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩
  refine le_trans ?_ (lintegral_mono_set hi)
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (g := fun _ => ENNReal.ofReal π) (fun _ ht => desde_esquina ht),
    setLIntegral_const, Real.volume_Ioo, sub_zero]

end Luz

