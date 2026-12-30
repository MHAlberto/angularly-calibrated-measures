import ACMGI.Rigidity

/-! Proposition 6.1. Radial loss and Euclidean distance to a nearest corner. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


def edgeGap (x : ℝ) := min x (1-x)
def nearestEnd (x : ℝ) : ℝ := if x ≤ 1-x then 0 else 1

/-- On the perimeter, one summand vanishes. -/
def vertexDistance (f : Light) := edgeGap f.origin.re + edgeGap f.origin.im

private lemma nearest_end {x : ℝ} (hx : x ∈ Icc 0 1) :
    (nearestEnd x = 0 ∨ nearestEnd x = 1) ∧ |x-nearestEnd x| = edgeGap x := by
  unfold nearestEnd edgeGap
  split
  · rename_i h
    exact ⟨.inl rfl,by rw [sub_zero,abs_of_nonneg hx.1,min_eq_left h]⟩
  · rename_i h
    exact ⟨.inr rfl,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2),
      min_eq_right (le_of_not_ge h)]⟩

private lemma gap_nonneg {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ edgeGap x :=
  le_min hx.1 (sub_nonneg.mpr hx.2)

private lemma gap_le {x y : ℝ} (h : y = 0 ∨ y = 1) : edgeGap x ≤ |x-y| := by
  rcases h with rfl|rfl
  · rw [sub_zero]; exact (min_le_left _ _).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (min_le_right _ _).trans (le_abs_self _)

lemma gap_zero (f : Light) : edgeGap f.origin.re = 0 ∨ edgeGap f.origin.im = 0 := by
  rcases f.onBoundary.2 with h|h|h|h <;> simp [edgeGap,h]

theorem vertexDistance_least (f : Light) :
    IsLeast {d : ℝ | ∃ z, Vertex z ∧ d = ‖f.origin-z‖} (vertexDistance f) := by
  obtain ⟨hx,hy⟩ := f.onBoundary.1
  obtain ⟨vx,ex⟩ := nearest_end hx
  obtain ⟨vy,ey⟩ := nearest_end hy
  constructor
  · let z : ℂ := ⟨nearestEnd f.origin.re, nearestEnd f.origin.im⟩
    refine ⟨z,⟨vx,vy⟩,?_⟩
    have he : ‖f.origin-z‖^2 = edgeGap f.origin.re ^ 2 + edgeGap f.origin.im ^ 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,← ex,← ey,sq_abs,sq_abs]
      simp only [z,Complex.sub_re,Complex.sub_im,pow_two]
    unfold vertexDistance
    rcases gap_zero f with h|h <;> rw [h] at he ⊢ <;>
      nlinarith [norm_nonneg (f.origin-z),gap_nonneg hx,gap_nonneg hy]
  · rintro _ ⟨z,hz,rfl⟩
    unfold vertexDistance
    rcases gap_zero f with h|h
    · rw [h,zero_add]
      exact (gap_le hz.2).trans (Complex.abs_im_le_norm (f.origin-z))
    rw [h,add_zero]
    exact (gap_le hz.1).trans (Complex.abs_re_le_norm (f.origin-z))

private lemma quadratic_gap {x : ℝ} (hx : x ∈ Icc 0 1) : 2 * edgeGap x ≤ 1 - (2*x-1)^2 := by
  unfold edgeGap
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h]
    nlinarith [hx.1,hx.2]
  · rw [min_eq_right h]
    nlinarith [hx.1,hx.2]

theorem distance_loss (f : Light) : vertexDistance f ≤ 2*(1-factor f) := by
  have he : factor f ^ 2 = radiusSq (normalizePoint f.origin)/2 :=
    Real.sq_sqrt (by linarith [(boundary_radii f.onBoundary).1])
  simp only [radiusSq,normalizePoint] at he
  unfold vertexDistance
  nlinarith [quadratic_gap f.onBoundary.1.1,quadratic_gap f.onBoundary.1.2,
    sq_nonneg (1-factor f)]

variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ} {ε : ℝ}

theorem radial_loss (ha : ∀ i, 0 ≤ a i) (hc : Covers F a) (he : ∑ i, a i ≤ π/2+ε) :
    ∑ i, (1-factor (F i))*a i ≤ ε := by
  simp_rw [sub_mul,one_mul]
  rw [Finset.sum_sub_distrib]
  linarith [weighted_bound ha hc]

theorem euclidean_loss (ha : ∀ i, 0 ≤ a i) (hc : Covers F a) (he : ∑ i, a i ≤ π/2+ε) :
    ∑ i, vertexDistance (F i)*a i ≤ 2*ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_loss ha hc he) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (distance_loss _) (ha i)

private lemma tail_bound {w : ι → ℝ} {d : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i*a i ≤ ε)
    (hd : 0 < d) (s : Finset ι) (hs : ∀ i ∈ s, d ≤ w i) :
    ∑ i ∈ s, a i ≤ ε/d := by
  rw [le_div_iff₀ hd,mul_comm,Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hs i hi) (ha i))
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => mul_nonneg (hw i) (ha i))).trans h)

theorem radial_stability (ha : ∀ i, 0 ≤ a i) (hc : Covers F a)
    (he : ∑ i, a i ≤ π/2+ε) {η : ℝ} (hη : 0 < η)
    (s : Finset ι) (hs : ∀ i ∈ s, factor (F i) ≤ 1-η) :
    ∑ i ∈ s, a i ≤ ε/η :=
  tail_bound ha (fun i => sub_nonneg.mpr (factor_range (F i)).2) (radial_loss ha hc he)
    hη s (fun i hi => by linarith [hs i hi])

theorem euclidean_stability (ha : ∀ i, 0 ≤ a i) (hc : Covers F a)
    (he : ∑ i, a i ≤ π/2+ε) {δ : ℝ} (hδ : 0 < δ)
    (s : Finset ι) (hs : ∀ i ∈ s, δ ≤ vertexDistance (F i)) :
    ∑ i ∈ s, a i ≤ 2*ε/δ :=
  tail_bound ha (fun i => add_nonneg (gap_nonneg (F i).onBoundary.1.1)
    (gap_nonneg (F i).onBoundary.1.2)) (euclidean_loss ha hc he) hδ s hs

end ACMGI
