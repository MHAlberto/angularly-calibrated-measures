import ACMGI.Square

/-! The position-weighted bound and its equality condition. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace ACMGI

/-- Distance to the center relative to the circumradius. -/
def factor (f : Light) : ℝ := √(radiusSq (normalizePoint f.origin) / 2)

lemma factor_range (f : Light) : factor f ∈ Icc 0 1 := by
  have h := (boundary_radii f.onBoundary).2
  exact ⟨sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩

private theorem projection_bound (p : ℂ) (t : ℝ) : foot p t ^ 2 ≤ radiusSq p := by
  unfold foot radiusSq
  have h := sin_sq_add_cos_sq t
  linarith [congrArg (fun u : ℝ => p.re^2*u) h, congrArg (fun u : ℝ => p.im^2*u) h,
    sq_nonneg (p.re*sin t - p.im*cos t)]

theorem weighted_ray (f : Light) (t : ℝ) :
    ray (foot (normalizePoint f.origin) t) (parameter (normalizePoint f.origin) t) ≤
      ENNReal.ofReal (factor f) * ENNReal.ofReal π := by
  let p := normalizePoint f.origin
  let c := parameter p t
  let s := foot p t
  have h₁ : 1 ≤ radiusSq p := (boundary_radii f.onBoundary).1
  have h₂ : radiusSq p ≤ 2 := (boundary_radii f.onBoundary).2
  have h₃ : s^2 ≤ radiusSq p := projection_bound p t
  have he : c = 1 - radiusSq p + s^2 := rfl
  change ray s c ≤ _
  rw [moment (show c ≤ s^2 by linarith)]
  by_cases hc : 0 < c
  · have hd : s ≤ factor f * √(1+c) := by
      have hf : factor f ^ 2 = radiusSq p / 2 := Real.sq_sqrt (by linarith)
      have hg : s^2 ≤ (factor f * √(1+c))^2 := by
        rw [mul_pow, hf, Real.sq_sqrt (by positivity), he]
        nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]
      nlinarith [mul_nonneg (factor_range f).1 (sqrt_nonneg (1+c))]
    rw [← chord_integral hc, ← mul_assoc, ← ENNReal.ofReal_mul (factor_range f).1]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hd) (zero_le _)
  · have hz : ∀ x : ℝ, weight (c-x^2) = 0 := fun x => weight_zero (by nlinarith)
    simp [hz]

theorem weighted_bound {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : Covers F a) : π/2 ≤ ∑ i, factor (F i) * a i := by
  have hp (i) := mul_nonneg (factor_range (F i)).1 (ha i)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => hp i))).mp
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal π)
    (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top).mp
  refine (covered_mass hc).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_mul (factor_range (F i)).1, ← mul_assoc, mul_comm (ENNReal.ofReal π)]
  exact integrated_bound (F i).start_range.2 (weighted_ray (F i))

def Vertex (p : ℂ) : Prop :=
  (p.re = 0 ∨ p.re = 1) ∧ (p.im = 0 ∨ p.im = 1)

theorem vertex_of_factor_one (f : Light) (h : factor f = 1) : Vertex f.origin := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := f.onBoundary.1
  have hu := (boundary_radii f.onBoundary).1
  have he : factor f ^ 2 = radiusSq (normalizePoint f.origin) / 2 := Real.sq_sqrt (by linarith)
  rw [h] at he
  simp only [radiusSq,normalizePoint] at he
  have a := mul_nonneg hx (sub_nonneg.mpr hx')
  have b := mul_nonneg hy (sub_nonneg.mpr hy')
  constructor
  · by_contra! hn
    nlinarith [mul_pos (lt_of_le_of_ne hx (Ne.symm hn.1)) (sub_pos.mpr (lt_of_le_of_ne hx' hn.2))]
  · by_contra! hn
    nlinarith [mul_pos (lt_of_le_of_ne hy (Ne.symm hn.1)) (sub_pos.mpr (lt_of_le_of_ne hy' hn.2))]

theorem only_vertices {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hc : Covers F a) (he : ∑ i, a i = π/2) (i : ι) :
    Vertex (F i).origin := by
  apply vertex_of_factor_one
  apply le_antisymm (factor_range (F i)).2
  by_contra! hi
  have hlt : ∑ j, factor (F j) * a j < ∑ j, a j := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_of_le_one_left (ha j).le (factor_range (F j)).2
    · exact ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_left (ha i) hi⟩
  exact (weighted_bound (fun j => (ha j).le) hc).not_gt (he ▸ hlt)

end ACMGI
