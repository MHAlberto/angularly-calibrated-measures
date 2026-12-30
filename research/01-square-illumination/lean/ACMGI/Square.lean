import ACMGI.Sector

/-! The unit square, its boundary, and coverage by finitely many closed beams. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace ACMGI

def Q : Set ℂ := {z | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc 0 1}
def boundary : Set ℂ :=
  {z | z ∈ Q ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1)}

structure Light where
  origin : ℂ
  onBoundary : origin ∈ boundary
  start : ℝ
  start_range : start ∈ Ioc (-π) π

def region (f : Light) (a : ℝ) : Set ℂ :=
  {z | z ∈ Q ∧ (z = f.origin ∨ (z-f.origin).arg ∈ arc f.start a)}

def Covers {ι : Type} (F : ι → Light) (a : ι → ℝ) : Prop :=
  ∀ z ∈ Q, ∃ i, z ∈ region (F i) (a i)

def normalizePoint (p : ℂ) : ℂ := ⟨2*p.re-1,2*p.im-1⟩
def restorePoint (z : ℂ) : ℂ := ⟨(z.re+1)/2,(z.im+1)/2⟩

theorem boundary_radii {p : ℂ} (hp : p ∈ boundary) : radiusSq (normalizePoint p) ∈ Icc 1 2 := by
  obtain ⟨⟨⟨hx,hx'⟩,hy,hy'⟩,h⟩ := hp
  have h₁ : (2*p.re-1)^2 ≤ 1 := by nlinarith
  have h₂ : (2*p.im-1)^2 ≤ 1 := by nlinarith
  change 1 ≤ (2*p.re-1)^2 + (2*p.im-1)^2 ∧ (2*p.re-1)^2 + (2*p.im-1)^2 ≤ 2
  refine ⟨?_, by linarith⟩
  rcases h with h|h|h|h <;> rw [h] <;> nlinarith [sq_nonneg (2*p.re-1), sq_nonneg (2*p.im-1)]

theorem disk_in_square {z : ℂ} (h : radiusSq z < 1) : restorePoint z ∈ Q := by
  unfold radiusSq at h
  simp only [Q, restorePoint, mem_setOf_eq, mem_Icc]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem displacement (z p : ℂ) :
    z - normalizePoint p = (↑(2 : ℝ) : ℂ) * (restorePoint z - p) := by
  apply Complex.ext <;> simp [normalizePoint, restorePoint] <;> ring

theorem transfer {z : ℂ} (hz : radiusSq z < 1) {f : Light} {a : ℝ}
    (h : restorePoint z ∈ region f a) : sectorDensity (normalizePoint f.origin) f.start a z = density z := by
  apply indicator_of_mem
  change (z - normalizePoint f.origin).arg ∈ arc f.start a
  have he := displacement z f.origin
  rcases h.2 with h | h
  · rw [h, sub_self, mul_zero] at he
    have hu := (boundary_radii f.onBoundary).1
    rw [← sub_eq_zero.mp he] at hu
    linarith
  · rw [he, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 2)]
    exact h

theorem covered_mass {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ}
    (hc : Covers F a) :
    ENNReal.ofReal π * ENNReal.ofReal (π/2) ≤
      ∑ i, ∫⁻ z, sectorDensity (normalizePoint (F i).origin) (F i).start (a i) z := by
  let g := fun i => sectorDensity (normalizePoint (F i).origin) (F i).start (a i)
  have hm : ∀ i, Measurable (g i) := fun _ => sectorDensity_measurable _ _ _
  have hd : ∀ z, density z ≤ ∑ i, g i z := by
    intro z
    by_cases hz : radiusSq z < 1
    · obtain ⟨i,hi⟩ := hc (restorePoint z) (disk_in_square hz)
      calc
        _ = g i z := (transfer hz hi).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => g j z) (fun j _ => zero_le _) (Finset.mem_univ i)
    · unfold density
      rw [weight_zero (sub_nonpos.mpr (le_of_not_gt hz))]
      exact zero_le _
  refine total_mass_lower.trans ((lintegral_mono hd).trans ?_)
  rw [lintegral_finset_sum Finset.univ (fun i _ => hm i)]

/-- Total aperture lower bound for arbitrary nonnegative apertures. -/
theorem total_angle_bound {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : Covers F a) : π/2 ≤ ∑ i, a i := by
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  apply (ENNReal.ofReal_le_ofReal_iff hs).mp
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal π)
    (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top).mp
  refine (covered_mass hc).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := boundary_radii (F i).onBoundary
  exact sector_bound hi.1 hi.2 (F i).start_range.2

end ACMGI
