import Iluminacion.Disco

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace Luz

/-- Ángulos principales de un sector antihorario con inicio b y amplitud a. -/
def arco (b a : ℝ) : Set ℝ :=
  Icc b (min π (b+a)) ∪ Icc (-π) (b+a-2*π)

lemma arco_medible (b a : ℝ) : MeasurableSet (arco b a) :=
  measurableSet_Icc.union measurableSet_Icc

lemma longitud {a b : ℝ} (hb : b ≤ π) :
    volume (arco b a) ≤ ENNReal.ofReal a := by
  unfold arco
  refine le_trans (measure_union_le _ _) ?_
  rw [Real.volume_Icc, Real.volume_Icc]
  rcases le_total π (b+a) with h | h
  · rw [min_eq_left h, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [min_eq_right h, ENNReal.ofReal_of_nonpos (show b+a-2*π - -π ≤ 0 by linarith),
      add_zero, add_sub_cancel_left]

def parte (p : ℂ) (b a : ℝ) : ℂ → ℝ≥0∞ :=
  {z | (z-p).arg ∈ arco b a}.indicator densidad

lemma parte_medible (p : ℂ) (b a : ℝ) : Measurable (parte p b a) :=
  densidad_medible.indicator ((Complex.measurable_arg.comp
    (measurable_id.sub measurable_const)) (arco_medible b a))

theorem parte_rayo (p : ℂ) (b a : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * parte p b a (p + vector r t)) =
    (arco b a).indicator (fun u => rayo (pie p u) (parametro p u)) t := by
  have hv : ∀ r ∈ Ioi (0 : ℝ), (p + vector r t - p).arg = t := by
    intro r hr
    rw [add_sub_cancel_left]
    unfold vector
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1, ht.2.le⟩
  by_cases h : t ∈ arco b a
  · rw [indicator_of_mem h, ← masa_rayo]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hi : p + vector r t ∈ {z | (z-p).arg ∈ arco b a} := by simpa only [mem_setOf_eq, hv r hr] using h
    simp only [parte, indicator_of_mem hi]
  · rw [indicator_of_notMem h]
    apply le_antisymm _ (zero_le _)
    have hz : (∫⁻ _r in Ioi (0 : ℝ), (0 : ℝ≥0∞)) = 0 := by simp
    refine le_trans (setLIntegral_mono' measurableSet_Ioi ?_) hz.le
    intro r hr
    have hi : p + vector r t ∉ {z | (z-p).arg ∈ arco b a} := by
      simp only [mem_setOf_eq, hv r hr, h, not_false_eq_true]
    simp only [parte, indicator_of_notMem hi, mul_zero, le_refl]

theorem cota_integrada {p : ℂ} {b a : ℝ} (hb : b ≤ π) {M : ℝ≥0∞}
    (h : ∀ t, rayo (pie p t) (parametro p t) ≤ M) :
    (∫⁻ z, parte p b a z) ≤ M * ENNReal.ofReal a := by
  rw [polares p (parte_medible p b a), setLIntegral_congr_fun measurableSet_Ioo
    (fun t ht => parte_rayo p b a ht)]
  refine le_trans (lintegral_mono_set (subset_univ _)) ?_
  rw [setLIntegral_univ, lintegral_indicator (arco_medible b a)]
  refine le_trans (setLIntegral_mono' (arco_medible b a) (g := fun _ => M) (fun t _ => h t)) ?_
  rw [setLIntegral_const]
  exact mul_le_mul_of_nonneg_left (longitud hb) (zero_le _)

theorem cota_sector {p : ℂ} (hp : 1 ≤ radio2 p) (hq : radio2 p ≤ 2)
    {b a : ℝ} (hb : b ≤ π) :
    (∫⁻ z, parte p b a z) ≤ ENNReal.ofReal π * ENNReal.ofReal a := by
  apply cota_integrada hb
  intro t
  exact cota_rayo (by unfold parametro; linarith) (by unfold parametro; linarith)

end Luz
