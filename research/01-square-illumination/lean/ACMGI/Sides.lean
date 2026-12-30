import ACMGI.Angles

/-! From any point in the square, a segment joining opposite sides
subtends at least half a right angle (π/4).
Only nonzero endpoint displacements are used. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


private lemma small_trig {t : ℝ} (ht : |t| < π/4) :
    |sin t| < cos t := by
  have h := abs_lt.mp ht
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have h2 : 0 < cos (2*t) :=
    cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  rw [cos_two_mul] at h2
  nlinarith [sq_abs (sin t),sin_sq_add_cos_sq t]

lemma small_angle {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : dist (v.arg : Angle) (w.arg : Angle) < π/4) :
    |v.im*w.re-v.re*w.im| < v.re*w.re+v.im*w.im := by
  rw [dist_eq_norm,norm_principal,← Angle.coe_sub] at h
  have hsc := small_trig h
  rw [Angle.sin_toReal,Angle.cos_toReal,Angle.sin_coe,Angle.cos_coe] at hsc
  have hm : 0 < ‖v‖*‖w‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw)
  have h' := mul_lt_mul_of_pos_left hsc hm
  rw [show ‖v‖*‖w‖*|sin (v.arg-w.arg)| = |‖v‖*‖w‖*sin (v.arg-w.arg)| by
    rw [abs_mul,abs_of_pos hm]] at h'
  have hs : ‖v‖*‖w‖ * sin (v.arg-w.arg) = v.im*w.re-v.re*w.im := by
    rw [sin_sub]
    calc
      _ = (‖v‖*sin v.arg)*(‖w‖*cos w.arg)-(‖v‖*cos v.arg)*(‖w‖*sin w.arg) := by ring
      _ = _ := by rw [Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg,
        Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  have hc : ‖v‖*‖w‖ * cos (v.arg-w.arg) = v.re*w.re+v.im*w.im := by
    rw [cos_sub]
    calc
      _ = (‖v‖*cos v.arg)*(‖w‖*cos w.arg)+(‖v‖*sin v.arg)*(‖w‖*sin w.arg) := by ring
      _ = _ := by rw [Complex.norm_mul_cos_arg,Complex.norm_mul_cos_arg,
        Complex.norm_mul_sin_arg,Complex.norm_mul_sin_arg]
  rwa [hs,hc] at h'

private lemma spanning_aux {u d e : ℝ} (hu : u ∈ Icc 0 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) :
    -u*(1-u) + d*e ≤ |d*(1-u)+u*e| := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  have h₂ := mul_nonneg h₀ h₁
  by_cases h : d*e ≤ 0
  · exact le_trans (by nlinarith : -u*(1-u)+d*e ≤ 0) (abs_nonneg _)
  rcases mul_pos_iff.mp (lt_of_not_ge h) with ⟨a,b⟩|⟨a,b⟩
  · have x : d*e ≤ d := by nlinarith [(abs_le.mp he).2]
    have y : d*e ≤ e := by nlinarith [(abs_le.mp hd).2]
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right x h₁, mul_le_mul_of_nonneg_left y h₀]
  · have x : d*e ≤ -d := by nlinarith [(abs_le.mp he).1]
    have y : d*e ≤ -e := by nlinarith [(abs_le.mp hd).1]
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_right x h₁, mul_le_mul_of_nonneg_left y h₀]

def Spans (x y : ℂ) : Prop :=
  (x.re = 0 ∧ y.re = 1) ∨ (x.im = 0 ∧ y.im = 1)

theorem opposite_sides {x y p : ℂ} (hx : x ∈ Q) (hy : y ∈ Q) (hp : p ∈ Q)
    (hxp : x ≠ p) (hyp : y ≠ p) (hs : Spans x y) :
    π/4 ≤ dist (bearing p x) (bearing p y) := by
  by_contra! h
  have ht := small_angle (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hyp) h
  simp only [Complex.sub_im,Complex.sub_re] at ht
  have dif {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : |a-b| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  rcases hs with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,zero_sub,neg_mul,sub_neg_eq_add] at ht
    exact (not_lt.mpr (spanning_aux hp.1 (dif hx.2 hp.2) (dif hy.2 hp.2))) ht
  · rw [a,b,zero_sub,neg_mul,show ∀ x y : ℝ, -x-y = -(y+x) by intros; ring,abs_neg,add_comm ((x.re-p.re)*(y.re-p.re))] at ht
    exact (not_lt.mpr (spanning_aux hp.2 (dif hx.1 hp.1) (dif hy.1 hp.1))) ht

end ACMGI
