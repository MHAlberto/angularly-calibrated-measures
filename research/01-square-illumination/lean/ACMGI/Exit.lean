import ACMGI.Angles

/-! A group of total aperture below π/2 misses a direction in every open
quadrant, even after excluding a prescribed point. Follow the direction
until a side is reached. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


def side (b : Bool) : ℝ := if b then 1 else 0

def pointsTo (b : Bool) (d : ℝ) : Prop := if b then 0 < d else d < 0

lemma quadrant_window (i j : Bool) :
    ∃ l u : ℝ, u-l = π/2 ∧ ∀ t ∈ Ioo l u,
      t ∈ Ioc (-π) π ∧ pointsTo i (cos t) ∧ pointsTo j (sin t) := by
  cases i <;> cases j
  · refine ⟨-π,-(π/2),by ring,fun t ht => ?_⟩
    obtain ⟨a,b⟩ := ht
    have hc := cos_pos_of_mem_Ioo (x:=t+π) ⟨by linarith [pi_pos],by linarith⟩
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < -t by linarith [pi_pos]) (by linarith)
    rw [cos_add_pi] at hc
    rw [sin_neg] at hs
    exact ⟨⟨a,by linarith [pi_pos]⟩,show cos t < 0 by linarith,show sin t < 0 by linarith⟩
  · refine ⟨π/2,π,by ring,fun t ht => ?_⟩
    obtain ⟨a,b⟩ := ht
    have hc := cos_pos_of_mem_Ioo (x:=π-t) ⟨by linarith [pi_pos],by linarith⟩
    rw [cos_pi_sub] at hc
    exact ⟨⟨by linarith [pi_pos],b.le⟩,show cos t < 0 by linarith,
      sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) b⟩
  · refine ⟨-(π/2),0,by ring,fun t ht => ?_⟩
    obtain ⟨a,b⟩ := ht
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < -t by linarith) (by linarith [pi_pos])
    rw [sin_neg] at hs
    exact ⟨⟨by linarith [pi_pos],by linarith [pi_pos]⟩,
      cos_pos_of_mem_Ioo ⟨a,by linarith [pi_pos]⟩,show sin t < 0 by linarith⟩
  · refine ⟨0,π/2,by ring,fun t ht => ?_⟩
    obtain ⟨a,b⟩ := ht
    exact ⟨⟨by linarith [pi_pos],by linarith [pi_pos]⟩,
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],b⟩,sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])⟩

lemma exit_time {b : Bool} {x d : ℝ} (hx : x ∈ Icc 0 1) (hne : x ≠ side b)
    (hd : pointsTo b d) :
    ∃ t : ℝ, 0 < t ∧ x + t*d = side b ∧ ∀ r ∈ Icc 0 t, x + r*d ∈ Icc 0 1 := by
  cases b
  · change d < 0 at hd
    change x ≠ 0 at hne
    have h : 0 < x := hx.1.lt_of_ne hne.symm
    refine ⟨(-x)/d,div_pos_of_neg_of_neg (neg_neg_of_pos h) hd,?_,?_⟩
    · rw [div_mul_cancel₀ _ hd.ne]; exact add_neg_cancel _
    · intro r hr
      have hl := (le_div_iff_of_neg hd).mp hr.2
      exact ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos hr.1 hd.le,hx.2]⟩
  · change 0 < d at hd
    change x ≠ 1 at hne
    have h := sub_pos.mpr (hx.2.lt_of_ne hne)
    refine ⟨(1-x)/d,div_pos h hd,?_,?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; change x+(1-x) = 1; ring
    · intro r hr
      have hu := (le_div_iff₀ hd).mp hr.2
      exact ⟨add_nonneg hx.1 (mul_nonneg hr.1 hd.le),by linarith⟩

variable {ι : Type} [Fintype ι] {p q : ℂ} {F : ι → Light} {a : ι → ℝ}

lemma missed_angle (ha : ∀ i, 0 ≤ a i) (hA : ∑ i, a i < π/2)
    (F : ι → Light) (b : ℝ) (i j : Bool) :
    ∃ t ∈ Ioc (-π) π, pointsTo i (cos t) ∧ pointsTo j (sin t) ∧
      t ≠ b ∧ ∀ k, t ∉ arc (F k).start (a k) := by
  obtain ⟨l,u,hw,hwin⟩ := quadrant_window i j
  let J := fun k => arc (F k).start (a k)
  suffices h : ¬ Ioo l u ⊆ {b} ∪ ⋃ k, J k by
    obtain ⟨t,ht,hm⟩ := not_subset.mp h
    obtain ⟨ht',hc,hs⟩ := hwin t ht
    exact ⟨t,ht',hc,hs,fun e => hm (Or.inl e),fun k hk => hm (Or.inr (mem_iUnion.mpr ⟨k,hk⟩))⟩
  intro he
  have h := (measure_mono (μ:=volume) he).trans (measure_union_le _ _)
  rw [Real.volume_Ioo, hw, measure_singleton,zero_add] at h
  have hu := (h.trans (measure_iUnion_fintype_le volume J)).trans
    (Finset.sum_le_sum fun k _ => arc_length (a := a k) (F k).start_range.2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => ha k)] at hu
  exact (not_le.mpr hA) ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ => ha k)).mp hu)

def traceRay (p : ℂ) (t r : ℝ) : ℂ := ⟨p.re+r*cos t,p.im+r*sin t⟩

lemma trace_arg {t r : ℝ} (p : ℂ) (ht : t ∈ Ioc (-π) π) (hr : 0 < r) :
    (traceRay p t r - p).arg = t := by
  rw [show traceRay p t r - p = (r:ℂ)*(Complex.cos t+Complex.sin t*Complex.I) by
    rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [traceRay,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im] <;> ring]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ht

lemma trace_ne {t r : ℝ} (p : ℂ) (hr : 0 < r) : traceRay p t r ≠ p := by
  intro he
  have h := Complex.ext_iff.mp he
  simp only [traceRay,add_eq_left,mul_eq_zero,hr.ne',false_or] at h
  have h' := sin_sq_add_cos_sq t
  rw [h.1,h.2] at h'
  norm_num at h'

/-- Reachable points share a connected subset of the second group's cover
with the first origin. Removing q makes radial projection continuous. -/
def Reach (S : Set ℂ) (p q x : ℂ) : Prop :=
  ∃ U : Set ℂ, IsPreconnected U ∧ p ∈ U ∧ x ∈ U ∧ U ⊆ S ∧ q ∉ U

theorem forced_exit {S : Set ℂ} (hS : IsClosed S) (hp : p ∈ Q) (hne : p ≠ q)
    (hf : ∀ k, (F k).origin = p) (ha : ∀ k, 0 ≤ a k) (hA : ∑ k, a k < π/2)
    (hc : ∀ z ∈ Q, (∃ k, z ∈ region (F k) (a k)) ∨ z ∈ S)
    {i j : Bool} (hi : p.re ≠ side i) (hj : p.im ≠ side j) :
    ∃ x ∈ Q, Reach S p q x ∧ (x.re = side i ∨ x.im = side j) := by
  obtain ⟨t,ht,hu,hv,htq,hmiss⟩ := missed_angle ha hA F (q-p).arg i j
  obtain ⟨b,hb,eb,xb⟩ := exit_time hp.1 hi hu
  obtain ⟨c,hc',ec,yc⟩ := exit_time hp.2 hj hv
  let d := min b c
  have hd : 0 < d := lt_min hb hc'
  let g := traceRay p t
  have hg : Continuous g := by
    have he : g = fun r : ℝ => p + (r:ℂ) * (⟨cos t,sin t⟩ : ℂ) := by
      funext r; apply Complex.ext <;> simp [g,traceRay]
    rw [he]
    fun_prop
  have h0 : g 0 = p := by apply Complex.ext <;> simp [g,traceRay]
  have hQ (r) (hr : r ∈ Icc 0 d) : g r ∈ Q :=
    ⟨xb r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩,yc r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩⟩
  have hsub : Ioc 0 d ⊆ g ⁻¹' S := by
    intro r hr
    apply (hc _ (hQ r ⟨hr.1.le,hr.2⟩)).resolve_left
    rintro ⟨k,_,h⟩
    rw [hf] at h
    have h' := h.resolve_left (trace_ne p hr.1)
    rw [show (g r-p).arg = t from trace_arg p ht hr.1] at h'
    exact hmiss k h'
  have hall := closure_minimal hsub (hS.preimage hg)
  rw [closure_Ioc hd.ne] at hall
  refine ⟨g d,hQ _ ⟨hd.le,le_rfl⟩,⟨g '' Icc 0 d,isPreconnected_Icc.image g hg.continuousOn,
    ⟨0,⟨le_rfl,hd.le⟩,h0⟩,⟨d,⟨hd.le,le_rfl⟩,rfl⟩,image_subset_iff.mpr hall,?_⟩,?_⟩
  · rintro ⟨r,hr,he⟩
    rcases hr.1.eq_or_lt with hr0|hr0
    · rw [← hr0,h0] at he
      exact hne he
    have h : (g r-p).arg = t := trace_arg p ht hr0
    rw [he] at h
    exact htq h.symm
  · change p.re+d*cos t = side i ∨ p.im+d*sin t = side j
    rcases le_total b c with h|h
    · exact .inl (by rw [show d = b from min_eq_left h]; exact eb)
    · exact .inr (by rw [show d = c from min_eq_right h]; exact ec)

lemma other_side (x : ℝ) : ∃ i, x ≠ side i := by
  by_cases h : x = 0
  · exact ⟨true,by change x ≠ 1; linarith⟩
  exact ⟨false,h⟩
end ACMGI
