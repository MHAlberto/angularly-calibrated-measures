import ACMGI.Optimum
import ACMGI.Rigidity

/-! Calibration and optimal total aperture. Measures live on the ambient
complex plane and vanish off Q. The disk coordinates are scaled by two. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


/-- Cost of a finite cover with variable aperture. -/
def costs : Set ℝ :=
  {t | ∃ (n : ℕ) (F : Fin n → Light) (a : Fin n → ℝ),
    (∀ i, a i ∈ Icc 0 (2*π)) ∧ Covers F a ∧ t = ∑ i, a i}

def full : Light := ⟨0,by simp [boundary,Q],0,⟨by linarith [pi_pos],pi_pos.le⟩⟩

lemma full_covers {x : ℂ} (h : x ∈ Q) : x ∈ region full (π/2) := by
  refine ⟨h,Or.inr (Or.inl ?_)⟩
  change (x-0).arg ∈ Icc 0 (min π (0+π/2))
  rw [sub_zero,zero_add,min_eq_right (by linarith [pi_pos])]
  exact quadrant h

theorem total_minimum : IsLeast costs (π/2) := by
  constructor
  · exact ⟨1,fun _ => full,fun _ => π/2,fun _ => ⟨by positivity,by linarith [pi_pos]⟩,
      fun _ h => ⟨0,full_covers h⟩,by simp⟩
  rintro _ ⟨n,F,a,ha,hc,rfl⟩
  exact total_angle_bound (fun i => (ha i).1) hc

def Calibrated (μ : Measure ℂ) : Prop :=
  μ Qᶜ = 0 ∧ ∀ f a, a ∈ Icc 0 (2*π) → μ (region f a) ≤ ENNReal.ofReal a

lemma Calibrated.weak {μ : Measure ℂ} (hμ : Calibrated μ) {ι : Type} [Fintype ι]
    {F : ι → Light} {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 (2*π))
    (hc : Covers F a) : μ Q ≤ ENNReal.ofReal (∑ i, a i) := by
  have h : Q ⊆ ⋃ i, region (F i) (a i) := fun z hz => mem_iUnion.mpr (hc z hz)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (ha i).1)]
  exact ((measure_mono h).trans (measure_iUnion_fintype_le μ _)).trans
    (Finset.sum_le_sum fun i _ => hμ.2 _ _ (ha i))

lemma Calibrated.bound {μ : Measure ℂ} (hμ : Calibrated μ) :
    μ Q ≤ ENNReal.ofReal (π/2) :=
  (measure_mono (show Q ⊆ region full (π/2) from fun _ h => full_covers h)).trans
    (hμ.2 _ _ ⟨by positivity,by linarith [pi_pos]⟩)

lemma Calibrated.finite {μ : Measure ℂ} (hμ : Calibrated μ) : IsFiniteMeasure μ := by
  constructor
  have h := measure_union_le (μ:=μ) Q Qᶜ
  rw [union_compl_self,hμ.1,add_zero] at h
  exact (h.trans hμ.bound).trans_lt ENNReal.ofReal_lt_top

lemma square_measurable : MeasurableSet Q :=
  (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Icc)

lemma region_measurable (f : Light) (a : ℝ) : MeasurableSet (region f a) :=
  square_measurable.inter ((measurableSet_singleton f.origin).union
    ((Complex.measurable_arg.comp (measurable_id.sub measurable_const)) (arc_measurable f.start a)))

lemma restore_measurable : Measurable restorePoint := by
  have he : restorePoint = fun z => (z+(⟨1,1⟩ : ℂ))/2 := by
    funext z
    apply Complex.ext <;> simp [restorePoint]
  rw [he]
  fun_prop

def diskMeasure : Measure ℂ := (volume.withDensity density).map restorePoint

lemma disk_apply {S : Set ℂ} (h : MeasurableSet S) :
    diskMeasure S = ∫⁻ z, (restorePoint ⁻¹' S).indicator density z := by
  rw [diskMeasure,Measure.map_apply restore_measurable h,withDensity_apply' density,
    lintegral_indicator (restore_measurable h)]

lemma disk_mass : diskMeasure Q = ∫⁻ z, density z := by
  rw [disk_apply square_measurable]
  apply lintegral_congr
  intro z
  by_cases h : radiusSq z < 1
  · exact indicator_of_mem (show z ∈ restorePoint ⁻¹' Q from disk_in_square h) _
  simp [Set.indicator,density,weight_zero (sub_nonpos.mpr (le_of_not_gt h))]

lemma disk_off : diskMeasure Qᶜ = 0 := by
  rw [disk_apply square_measurable.compl]
  have hz : (restorePoint ⁻¹' Qᶜ).indicator density = 0 := by
    funext z
    by_cases h : radiusSq z < 1
    · exact indicator_of_notMem (show z ∉ restorePoint ⁻¹' Qᶜ from fun hn => hn (disk_in_square h)) _
    simp [Set.indicator,density,weight_zero (sub_nonpos.mpr (le_of_not_gt h))]
  rw [hz]
  simp

lemma disk_sector (f : Light) (a : ℝ) :
    diskMeasure (region f a) ≤ ENNReal.ofReal π * ENNReal.ofReal a := by
  rw [disk_apply (region_measurable f a)]
  refine le_trans ?_ (sector_bound (boundary_radii f.onBoundary).1 (boundary_radii f.onBoundary).2
    (a := a) f.start_range.2)
  apply lintegral_mono
  intro z
  by_cases hm : z ∈ restorePoint ⁻¹' region f a
  · rw [indicator_of_mem hm]
    by_cases h : radiusSq z < 1
    · exact (transfer (f:=f) (a:=a) h hm).symm.le
    rw [density,weight_zero (sub_nonpos.mpr (le_of_not_gt h))]
    exact zero_le _
  rw [indicator_of_notMem hm]
  exact zero_le _

theorem density_mass : (∫⁻ z, density z) = ENNReal.ofReal π * ENNReal.ofReal (π/2) := by
  refine le_antisymm ?_ total_mass_lower
  rw [← disk_mass]
  exact (measure_mono (show Q ⊆ region full (π/2) from fun _ h => full_covers h)).trans
    (disk_sector full _)

/-- Undo the factor π in the Lean chord integral. -/
def radialMeasure : Measure ℂ := (ENNReal.ofReal π)⁻¹ • diskMeasure

theorem radial_calibrated : Calibrated radialMeasure := by
  constructor
  · simp [radialMeasure,Measure.smul_apply,disk_off]
  intro f a _
  rw [radialMeasure,Measure.smul_apply,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (disk_sector f a) (zero_le _)).trans_eq
    (ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top)

theorem radial_mass : radialMeasure Q = ENNReal.ofReal (π/2) := by
  rw [radialMeasure,Measure.smul_apply,smul_eq_mul,disk_mass,density_mass]
  exact ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top

def dualValues : Set ℝ≥0∞ := {v | ∃ μ, Calibrated μ ∧ μ Q = v}

theorem dual_maximum : IsGreatest dualValues (ENNReal.ofReal (π/2)) := by
  refine ⟨⟨radialMeasure,radial_calibrated,radial_mass⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  exact hμ.bound

theorem strong_duality : sSup dualValues = ENNReal.ofReal (sInf costs) := by
  rw [dual_maximum.csSup_eq,total_minimum.csInf_eq]

end ACMGI
