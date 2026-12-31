import ACMGI.Crossing
import ACMGI.Limits

/-! A sequence of covers with two or more labelled blocks cannot converge
to an optimal fan. An off-corner visitor would have to turn back towards
the corner while still covering its private interior point. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

lemma acute_dot {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : dist (v.arg : Angle) (w.arg : Angle) < π/2) :
    0 < v.re*w.re+v.im*w.im := by
  rw [dist_eq_norm,norm_principal,← Angle.coe_sub,abs_lt] at h
  have ht := cos_pos_of_mem_Ioo h
  rw [Angle.cos_toReal,Angle.cos_coe] at ht
  have hp := mul_pos (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw)) ht
  have hc : ‖v‖*‖w‖ * cos (v.arg-w.arg) = v.re*w.re+v.im*w.im := by
    rw [cos_sub]
    calc
      _ = (‖v‖*cos v.arg)*(‖w‖*cos w.arg)+(‖v‖*sin v.arg)*(‖w‖*sin w.arg) := by ring
      _ = _ := by rw [Complex.norm_mul_cos_arg,Complex.norm_mul_cos_arg,
        Complex.norm_mul_sin_arg,Complex.norm_mul_sin_arg]
  rwa [hc] at hp

lemma backward {p x : ℝ} {y : ℕ → ℝ} (hp : p = 0 ∨ p = 1) (hx : x ∈ Ioo 0 1)
    (hy : ∀ k, y k ∈ Icc 0 1) (ht : Tendsto y atTop (𝓝 p)) :
    ∀ᶠ k in atTop, (p-y k)*(x-y k) ≤ 0 := by
  rcases hp with rfl|rfl
  · filter_upwards [ht.eventually_lt_const hx.1] with k hk
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy k).1) (sub_nonneg.mpr hk.le)
  filter_upwards [ht.eventually_const_lt hx.2] with k hk
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy k).2) (sub_nonpos.mpr hk.le)

variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ℝ}
  {G : ℕ → ι → Light} {b : ℕ → ℝ}

lemma Approaches.avoid (h : Approaches G b F a) (he : Tight F a) (ha : a < π/2) (i : ι) :
    ∀ᶠ k in atTop, (F i).origin ≠ (G k i).origin → (F i).origin ∉ cap (G k i) (b k) := by
  obtain ⟨z,hz,hn⟩ := he.privatePoint i
  have hx := core_inside hz
  have hp := he.vertex i
  have h₁ := backward hp.1 hx.1 (fun k => (G k i).onBoundary.1.1)
    (Complex.continuous_re.continuousAt.tendsto.comp (h.points i))
  have h₂ := backward hp.2 hx.2 (fun k => (G k i).onBoundary.1.2)
    (Complex.continuous_im.continuousAt.tendsto.comp (h.points i))
  have hm : ∀ᶠ k in atTop, ∀ j : {j // j ≠ i}, z ∉ cap (G k j.val) (b k) :=
    eventually_all.mpr fun j => h.miss (fun hj => hn (mem_iUnion.mpr ⟨j,hj⟩))
  filter_upwards [h₁,h₂,hm,h.widths.eventually_lt_const ha] with k hu hv hw hk
  intro hne hc
  obtain ⟨j,hj⟩ := h.covers k z (core_square hz)
  have hj' := region_cap (h.bounds k).2 hj
  have hij : j = i := by
    by_contra hji
    exact hw ⟨j,hji⟩ hj'
  subst j
  have hd := (cap_diameter hc hj' hne (core_ne hz _)).trans_lt hk
  have ht := acute_dot (sub_ne_zero.mpr hne) (sub_ne_zero.mpr (core_ne hz (G k i))) hd
  exact ht.not_ge (add_nonpos hu hv)

lemma local_cost (F : ι → Light) (p : ℂ) (hp : p ∈ Q) (ha : a ∈ Icc 0 (2*π))
    (hc : Covers F (fun _ => a)) (hn : ∀ i, p ≠ (F i).origin → p ∉ cap (F i) a) :
    π/2 ≤ (Fintype.card {i // (F i).origin = p} : ℝ) * a := by
  classical
  by_contra! hh
  let J := {i // (F i).origin = p}
  have hs : (∑ _ : J, a) < π/2 := by simpa [J] using hh
  have hf (z) (hz : z ∈ Q) : (∃ i : J, z ∈ region (F i.val) a) ∨ z ∈ outsideGroup F a p := by
    obtain ⟨i,hi⟩ := hc z hz
    by_cases h : (F i).origin = p
    · exact .inl ⟨⟨i,h⟩,hi⟩
    exact .inr (mem_iUnion.mpr ⟨⟨i,h⟩,region_cap ha.2 hi⟩)
  obtain ⟨u,hu⟩ := other_side p.re
  obtain ⟨v,hv⟩ := other_side p.im
  obtain ⟨_,_,⟨_,_,hm,_,hsub,_⟩,_⟩ :=
    forced_exit (F:=fun i : J => F i.val) (a:=fun _ => a) (outside_closed F a p)
      hp (show p ≠ p+1 by simp) (fun i => i.property) (fun _ => ha.1) hs hf hu hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub hm)
  exact hn i.val (Ne.symm i.property) hi


theorem Approaches.no_fan (h : Approaches G b F a) (he : Tight F a)
    (hd : ∀ k, ∃ i j, (G k i).origin ≠ (G k j).origin) (i : ι) :
    ∃ j, (F j).origin ≠ (F i).origin := by
  classical
  by_contra! hall
  let p := (F i).origin
  obtain ⟨u,v,huv⟩ := hd 0
  have hne : u ≠ v := by rintro rfl; exact huv rfl
  have hn : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨u,v,hne⟩
  have hn' : (1:ℝ) < Fintype.card ι := by exact_mod_cast hn
  have ha : a < π/2 := by nlinarith [he.total,he.pos]
  have hsmall : ((Fintype.card ι : ℝ)-1)*a < π/2 := by linarith [he.total,he.pos]
  have hav : ∀ᶠ k in atTop, ∀ j, p ≠ (G k j).origin → p ∉ cap (G k j) (b k) := by
    apply eventually_all.mpr
    intro j
    have hh := h.avoid he ha j
    rw [hall j] at hh
    exact hh
  obtain ⟨k,hk,hlt⟩ := (hav.and ((h.widths.const_mul ((Fintype.card ι : ℝ)-1)).eventually_lt_const hsmall)).exists
  have hb := local_cost (G k) p (F i).onBoundary.1 (h.bounds k) (h.covers k) hk
  have hnz : ∃ j, (G k j).origin ≠ p := by
    by_contra! hf
    obtain ⟨x,y,hxy⟩ := hd k
    exact hxy ((hf x).trans (hf y).symm)
  obtain ⟨j,hj⟩ := hnz
  have hpos : 0 < Fintype.card {l // ¬ (G k l).origin = p} :=
    Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩
  rw [Fintype.card_subtype_compl] at hpos
  have hle : (Fintype.card {l // (G k l).origin = p} : ℝ) + 1 ≤ Fintype.card ι := by
    exact_mod_cast (show Fintype.card {l // (G k l).origin = p} + 1 ≤ Fintype.card ι by omega)
  exact hlt.not_ge (hb.trans (mul_le_mul_of_nonneg_right (by linarith) (h.bounds k).1))

end ACMGI
