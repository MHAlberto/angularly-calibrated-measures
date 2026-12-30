import ACMGI.Disk

/-! Control angular intervals across the branch cut and integrate their masses. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace ACMGI

/-- Principal arguments in a counterclockwise arc starting at b, of length a. -/
def arc (b a : ℝ) : Set ℝ :=
  Icc b (min π (b+a)) ∪ Icc (-π) (b+a-2*π)

lemma arc_measurable (b a : ℝ) : MeasurableSet (arc b a) :=
  measurableSet_Icc.union measurableSet_Icc

lemma arc_length {a b : ℝ} (hb : b ≤ π) :
    volume (arc b a) ≤ ENNReal.ofReal a := by
  unfold arc
  refine le_trans (measure_union_le _ _) ?_
  rw [Real.volume_Icc, Real.volume_Icc]
  rcases le_total π (b+a) with h | h
  · rw [min_eq_left h, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [min_eq_right h, ENNReal.ofReal_of_nonpos (show b+a-2*π - -π ≤ 0 by linarith),
      add_zero, add_sub_cancel_left]

def sectorDensity (p : ℂ) (b a : ℝ) : ℂ → ℝ≥0∞ :=
  {z | (z-p).arg ∈ arc b a}.indicator density

lemma sectorDensity_measurable (p : ℂ) (b a : ℝ) : Measurable (sectorDensity p b a) :=
  density_measurable.indicator ((Complex.measurable_arg.comp
    (measurable_id.sub measurable_const)) (arc_measurable b a))

theorem sector_ray (p : ℂ) (b a : ℝ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * sectorDensity p b a (p + vector r t)) =
    (arc b a).indicator (fun u => ray (foot p u) (parameter p u)) t := by
  have hv : ∀ r ∈ Ioi (0 : ℝ), (p + vector r t - p).arg = t := by
    intro r hr
    rw [add_sub_cancel_left]
    unfold vector
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1, ht.2.le⟩
  by_cases h : t ∈ arc b a
  · rw [indicator_of_mem h, ← ray_mass]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hi : p + vector r t ∈ {z | (z-p).arg ∈ arc b a} := by simpa only [mem_setOf_eq, hv r hr] using h
    simp only [sectorDensity, indicator_of_mem hi]
  · rw [indicator_of_notMem h]
    apply le_antisymm _ (zero_le _)
    have hz : (∫⁻ _r in Ioi (0 : ℝ), (0 : ℝ≥0∞)) = 0 := by simp
    refine le_trans (setLIntegral_mono' measurableSet_Ioi ?_) hz.le
    intro r hr
    have hi : p + vector r t ∉ {z | (z-p).arg ∈ arc b a} := by
      simp only [mem_setOf_eq, hv r hr, h, not_false_eq_true]
    simp only [sectorDensity, indicator_of_notMem hi, mul_zero, le_refl]

theorem integrated_bound {p : ℂ} {b a : ℝ} (hb : b ≤ π) {M : ℝ≥0∞}
    (h : ∀ t, ray (foot p t) (parameter p t) ≤ M) :
    (∫⁻ z, sectorDensity p b a z) ≤ M * ENNReal.ofReal a := by
  rw [polar_formula p (sectorDensity_measurable p b a), setLIntegral_congr_fun measurableSet_Ioo
    (fun t ht => sector_ray p b a ht)]
  refine le_trans (lintegral_mono_set (subset_univ _)) ?_
  rw [setLIntegral_univ, lintegral_indicator (arc_measurable b a)]
  refine le_trans (setLIntegral_mono' (arc_measurable b a) (g := fun _ => M) (fun t _ => h t)) ?_
  rw [setLIntegral_const]
  exact mul_le_mul_of_nonneg_left (arc_length hb) (zero_le _)

theorem sector_bound {p : ℂ} (hp : 1 ≤ radiusSq p) (hq : radiusSq p ≤ 2)
    {b a : ℝ} (hb : b ≤ π) :
    (∫⁻ z, sectorDensity p b a z) ≤ ENNReal.ofReal π * ENNReal.ofReal a := by
  apply integrated_bound hb
  intro t
  exact ray_bound (by unfold parameter; linarith) (by unfold parameter; linarith)

end ACMGI
