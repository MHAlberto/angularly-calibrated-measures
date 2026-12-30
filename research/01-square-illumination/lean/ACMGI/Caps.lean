import ACMGI.Angles
import ACMGI.Duality

/-! Coordinate-free axes are convenient under perturbation. This file relates
them exactly to the principal-argument definition in Square. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


def aimed (p : ℂ) (hp : p ∈ boundary) (θ : Angle) (a : ℝ) : Light where
  origin := p
  onBoundary := hp
  start := (θ - ((a/2 : ℝ) : Angle)).toReal
  start_range := Angle.toReal_mem_Ioc _

lemma axis_aimed (p : ℂ) (hp : p ∈ boundary) (θ : Angle) (a : ℝ) :
    axis (aimed p hp θ a) a = θ := by
  unfold axis aimed
  simp only [Angle.coe_add,Angle.coe_toReal,sub_add_cancel]

lemma arc_of_lift {s t a x : ℝ} (hs : s ∈ Ioc (-π) π) (ht : t ∈ Ioc (-π) π)
    (hx : x ∈ Icc s (s+a)) (he : (t : Angle) = (x : Angle)) (ha : a ≤ 2*π) :
    t ∈ arc s a := by
  have h := congrArg Angle.toReal he
  rw [Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ht] at h
  obtain ⟨hl,hu⟩ := hx
  rcases le_or_gt x π with hπ|hπ
  · rw [Angle.toReal_coe_eq_self_iff.mpr ⟨hs.1.trans_le hl,hπ⟩] at h
    exact .inl ⟨by linarith,le_min ht.2 (by linarith)⟩
  · have eq : (x : Angle) = ((x-2*π : ℝ) : Angle) := by
      rw [Angle.coe_sub,Angle.coe_two_pi,sub_zero]
    rw [eq,Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith [hs.2]⟩] at h
    exact .inr ⟨ht.1.le,by linarith⟩

lemma cap_region {f : Light} {a : ℝ} {z : ℂ} (ha : a ≤ 2*π)
    (hz : z ∈ Q) (h : z ∈ cap f a) : z ∈ region f a := by
  refine ⟨hz,?_⟩
  rcases h with h|h
  · exact .inl h
  right
  rw [dist_eq_norm,norm_principal,abs_le] at h
  let u := bearing f.origin z - axis f a
  apply arc_of_lift (x := f.start+a/2+u.toReal) f.start_range
    ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩ _ _ ha
  · change -(a/2) ≤ u.toReal ∧ u.toReal ≤ a/2 at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · rw [Angle.coe_add,Angle.coe_toReal]
    change bearing f.origin z = axis f a + (bearing f.origin z - axis f a)
    rw [add_comm,sub_add_cancel]

lemma square_compact : IsCompact Q := by
  have h : IsClosed Q := (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)
  apply (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset h
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  have he := Complex.sq_norm z
  rw [Complex.normSq_apply] at he
  nlinarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

end ACMGI
