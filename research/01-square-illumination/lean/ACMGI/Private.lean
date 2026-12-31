import ACMGI.Loads

/-! Equality leaves each lamp a private point and excludes open overlaps
inside the inscribed disk. These statements are local to the disk. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

def core : Set ℂ := {x | radiusSq (normalizePoint x) < 1}

lemma core_open : IsOpen core := by
  have hc : Continuous (fun x => radiusSq (normalizePoint x)) := by
    unfold normalizePoint radiusSq
    dsimp
    fun_prop
  exact isOpen_lt hc continuous_const

lemma core_inside {x : ℂ} (hx : x ∈ core) :
    x.re ∈ Ioo 0 1 ∧ x.im ∈ Ioo 0 1 := by
  change (2*x.re-1)^2+(2*x.im-1)^2 < 1 at hx
  constructor <;> constructor <;> nlinarith [sq_nonneg (2*x.re-1),sq_nonneg (2*x.im-1)]

lemma core_square : core ⊆ Q := fun _ h =>
  ⟨Ioo_subset_Icc_self (core_inside h).1,Ioo_subset_Icc_self (core_inside h).2⟩

lemma core_mass : radialMeasure core = ENNReal.ofReal (π/2) := by
  have he (z) : normalizePoint (restorePoint z) = z := by
    apply Complex.ext <;> simp [normalizePoint,restorePoint] <;> ring
  rw [radialMeasure,Measure.smul_apply,smul_eq_mul,disk_apply core_open.measurableSet]
  have h : (restorePoint ⁻¹' core).indicator density = density := by
    funext z
    by_cases hz : radiusSq z < 1
    · exact indicator_of_mem (by simp [core,he,hz] : z ∈ restorePoint ⁻¹' core) _
    simp [Set.indicator,density,weight_zero (sub_nonpos.mpr (le_of_not_gt hz))]
  rw [h,density_mass,ENNReal.inv_mul_cancel_left
    (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top]

lemma core_pos {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) (hs : U ⊆ core) :
    0 < radialMeasure U := by
  rw [radialMeasure,Measure.smul_apply,smul_eq_mul,diskMeasure,
    Measure.map_apply restore_measurable ho.measurableSet,withDensity_apply _ (restore_measurable ho.measurableSet)]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ne_of_gt ((setLIntegral_pos_iff density_measurable).mpr ?_))
  have hc : Continuous restorePoint := by
    have h : restorePoint = fun z => (z+(⟨1,1⟩ : ℂ))/2 := by
      funext z
      apply Complex.ext <;> simp [restorePoint]
    rw [h]; fun_prop
  obtain ⟨x,hx⟩ := hu
  have hn : (restorePoint ⁻¹' U).Nonempty :=
    ⟨normalizePoint x,by rw [mem_preimage,show restorePoint (normalizePoint x) = x by
      apply Complex.ext <;> simp [normalizePoint,restorePoint]]; exact hx⟩
  apply lt_of_lt_of_le ((ho.preimage hc).measure_pos volume hn)
  apply measure_mono
  intro z hz
  refine ⟨?_,hz⟩
  have h := hs (show restorePoint z ∈ U from hz)
  change radiusSq (normalizePoint (restorePoint z)) < 1 at h
  rw [show normalizePoint (restorePoint z) = z by
    apply Complex.ext <;> simp [normalizePoint,restorePoint] <;> ring] at h
  change density z ≠ 0
  apply ne_of_gt
  have := sub_pos.mpr h
  unfold density weight
  exact ENNReal.ofReal_pos.mpr (by positivity)

variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ℝ}

structure Tight (F : ι → Light) (a : ℝ) : Prop where
  pos : 0 < a
  top : a ≤ π/2
  cover : Covers F (fun _ => a)
  total : (Fintype.card ι : ℝ) * a = π/2

def others (F : ι → Light) (a : ℝ) (i : ι) :=
  ⋃ j : {j // j ≠ i}, cap (F j.val) a

lemma others_closed (F : ι → Light) (a : ℝ) (i : ι) : IsClosed (others F a i) :=
  isClosed_iUnion_of_finite fun _ => closed_cap _ _

lemma Tight.vertex (h : Tight F a) (i : ι) : Vertex (F i).origin :=
  only_vertices (fun _ => h.pos) h.cover (by simpa using h.total) i

lemma Tight.budget (h : Tight F a) (i : ι) :
    radialMeasure (core ∩ others F a i) ≤ ENNReal.ofReal (π/2-a) := by
  classical
  let R := fun j : {j // j ≠ i} => region (F j.val) a
  have hs : core ∩ others F a i ⊆ ⋃ j, R j := by
    rintro x ⟨hx,ht⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨j,cap_region (by linarith [h.top,pi_pos]) (core_square hx) hj⟩
  refine ((measure_mono hs).trans (measure_iUnion_fintype_le _ _)).trans ?_
  have he : (∑ _ : {j // j ≠ i}, a) = π/2-a := by
    have ht := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) (fun _ => a)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h.total] at ht ⊢
    simp at ht ⊢
    linarith
  rw [← he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => h.pos.le)]
  exact Finset.sum_le_sum fun j _ => radial_calibrated.2 _ _ ⟨h.pos.le,by linarith [h.top,pi_pos]⟩

lemma Tight.privatePoint (h : Tight F a) (i : ι) :
    ∃ x ∈ core, x ∉ others F a i := by
  by_contra! hn
  have hs : core ⊆ core ∩ others F a i := fun x hx => ⟨hx,hn x hx⟩
  have ht := (measure_mono hs).trans (h.budget i)
  rw [core_mass] at ht
  linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr h.top)).mp ht,h.pos]

lemma Tight.no_overlap (h : Tight F a) (i : ι) {U : Set ℂ} (ho : IsOpen U)
    (hu : U.Nonempty) (hs : U ⊆ core) (hi : U ⊆ cap (F i) a)
    (hj : U ⊆ others F a i) : False := by
  let A := region (F i) a
  let B := core ∩ others F a i
  have ha : a ≤ 2*π := by linarith [h.top,pi_pos]
  have hc : core ⊆ B ∪ A := by
    intro z hz
    obtain ⟨j,hj⟩ := h.cover z (core_square hz)
    by_cases e : j = i
    · subst j; exact .inr hj
    exact .inl ⟨hz,mem_iUnion.mpr ⟨⟨j,e⟩,region_cap ha hj⟩⟩
  have hs' : U ⊆ B ∩ A := fun _ hz => ⟨⟨hs hz,hj hz⟩,cap_region ha (core_square (hs hz)) (hi hz)⟩
  have ht := add_le_add (measure_mono (μ := radialMeasure) hc) (measure_mono (μ := radialMeasure) hs')
  rw [measure_union_add_inter B (region_measurable _ _),core_mass] at ht
  have hb := ht.trans (add_le_add (h.budget i) (radial_calibrated.2 (F i) a ⟨h.pos.le,ha⟩))
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h.top) h.pos.le,sub_add_cancel] at hb
  exact (core_pos ho hu hs).not_ge (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    (by rwa [add_zero]))

end ACMGI
