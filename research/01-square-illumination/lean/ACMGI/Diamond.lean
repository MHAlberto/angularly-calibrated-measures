import ACMGI.Crossing

/-! The two halves of a line segment joining adjacent side midpoints
parametrize the two open half-quadrants at a corner. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

def cut (p : ℂ) (t : ℝ) : ℂ :=
  ⟨p.re+(1-2*p.re)*(1-t)/2,p.im+(1-2*p.im)*t/2⟩

lemma cut_cont (p) : Continuous (cut p) := by
  have he : cut p = fun t => (↑(p.re+(1-2*p.re)*(1-t)/2) : ℂ) +
      ↑(p.im+(1-2*p.im)*t/2)*Complex.I := by
    funext t; apply Complex.ext <;> simp [cut]
  rw [he]; fun_prop

variable {p q : ℂ} {t : ℝ}

lemma cut_core (hp : Vertex p) (ht : t ∈ Ioo 0 1) : cut p t ∈ core := by
  change (2*(p.re+(1-2*p.re)*(1-t)/2)-1)^2+(2*(p.im+(1-2*p.im)*t/2)-1)^2 < 1
  rcases hp with ⟨hx|hx,hy|hy⟩ <;> rw [hx,hy] <;> nlinarith [ht.1,ht.2]

lemma cut_transverse (hp : Vertex p) (hq : Vertex q) (hne : q ≠ p)
    (ht : t ∈ Ioo 0 1) (hm : t ≠ 1/2) : transverse p (cut p t) q := by
  unfold transverse cut
  dsimp
  rw [ne_eq,Complex.ext_iff] at hne
  rcases hp with ⟨hx|hx,hy|hy⟩ <;> rcases hq with ⟨hu|hu,hv|hv⟩ <;>
    simp [hx,hy,hu,hv] at hne <;> simp only [hx,hy,hu,hv] <;>
    first | exact hm | (intro he; exfalso; linarith [ht.1,ht.2]) | (intro he; apply hm; linarith)

lemma cut_representation (hp : Vertex p) {x : ℂ} (hx : x ∈ core) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ r : ℝ, 0 < r ∧ along p (cut p t) r = x := by
  let u := (1-2*p.re)*(x.re-p.re)
  let v := (1-2*p.im)*(x.im-p.im)
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := core_inside hx
  have hu : 0 < u := by unfold u; rcases hp.1 with h|h <;> rw [h] <;> linarith
  have hv : 0 < v := by unfold v; rcases hp.2 with h|h <;> rw [h] <;> linarith
  have hx' : (1-2*p.re)*u = x.re-p.re := by
    unfold u; rcases hp.1 with h|h <;> rw [h] <;> ring
  have hy' : (1-2*p.im)*v = x.im-p.im := by
    unfold v; rcases hp.2 with h|h <;> rw [h] <;> ring
  have hsum : 0 < u+v := by positivity
  refine ⟨v/(u+v),⟨by positivity,(div_lt_one hsum).mpr (by linarith)⟩,2*(u+v),by positivity,?_⟩
  apply Complex.ext <;> simp [along,cut] <;> field_simp <;> nlinarith

lemma cut_angle (hp : Vertex p) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    π/4 ≤ dist (bearing p (cut p u)) (bearing p (cut p (1/2))) := by
  have hn (v) : cut p v ≠ p := by
    intro e
    have h := Complex.ext_iff.mp e
    simp only [cut] at h
    rcases hp with ⟨hx|hx,hy|hy⟩ <;> rw [hx,hy] at h <;> linarith [h.1,h.2]
  by_contra! h
  have hd := small_angle (sub_ne_zero.mpr (hn u)) (sub_ne_zero.mpr (hn (1/2))) h
  simp only [cut,Complex.sub_re,Complex.sub_im] at hd
  rcases hp with ⟨hx|hx,hy|hy⟩ <;> rcases hu with rfl|rfl <;> rw [hx,hy] at hd <;> norm_num at hd

variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ℝ}

lemma Tight.cut_private (h : Tight F a) (i : ι) (he : (F i).origin = p) :
    ∃ t ∈ Ioo (0:ℝ) 1, t ≠ 1/2 ∧ cut p t ∈ privateRays F a p := by
  obtain ⟨x,hx,hno⟩ := h.privatePoint i
  obtain ⟨t,ht,r,hr,hrx⟩ := cut_representation (he ▸ h.vertex i : Vertex p) hx
  have ht' : cut p t ∈ privateRays F a p := by
    refine ⟨r,hr,hrx.symm ▸ hx,?_⟩
    rw [hrx]
    intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    have hn : j.val ≠ i := fun e => j.property (e.symm ▸ he)
    exact hno (mem_iUnion.mpr ⟨⟨j.val,hn⟩,hj⟩)
  have hn := ((isOpen_Ioo.inter ((private_open F a p).preimage (cut_cont p))).mem_nhds
    (show t ∈ Ioo (0:ℝ) 1 ∩ cut p ⁻¹' privateRays F a p from ⟨ht,ht'⟩))
  obtain ⟨s,⟨hs,hp⟩,hs'⟩ := (infinite_of_mem_nhds _ hn).exists_notMem_finite (finite_singleton (1/2:ℝ))
  exact ⟨s,hs,hs',hp⟩


/-- A single private direction forces a full open half of the cut. -/
lemma Tight.half_cost (h : Tight F a) (hp : Vertex p) {l u : ℝ} (hlu : l < u)
    (hs : ∀ t ∈ Ioo l u, t ∈ Ioo (0:ℝ) 1 ∧ t ≠ 1/2)
    (ht : t ∈ Ioo l u) (hc : cut p t ∈ privateRays F a p)
    (hd : π/4 ≤ dist (bearing p (cut p l)) (bearing p (cut p u))) :
    π/4 ≤ (Fintype.card {j // (F j).origin = p} : ℝ) * a := by
  classical
  let A := cut p ⁻¹' privateRays F a p
  let B := cut p ⁻¹' otherRays F a p
  have hcov : Ioo l u ⊆ A ∪ B := by
    intro s hsu
    obtain ⟨h₁,h₂⟩ := hs s hsu
    exact dichotomy (F:=F) (a:=a) (p:=p) (cut_core hp h₁)
      (fun i hi => cut_transverse hp (h.vertex i) hi h₁ h₂)
  let S := ⋃ j : {j // (F j).origin = p}, cap (F j.val) a
  have hclosed : IsClosed S := isClosed_iUnion_of_finite fun _ => closed_cap _ _
  have hsub : Ioo l u ⊆ cut p ⁻¹' S := by
    intro s hsu
    have ha : s ∈ A := by
      apply (hcov hsu).resolve_right
      intro hb
      obtain ⟨x,_,hx,hy⟩ := isPreconnected_Ioo A B
        ((private_open F a p).preimage (cut_cont p)) ((other_open F a p).preimage (cut_cont p))
        hcov ⟨t,ht,hc⟩ ⟨s,hsu,hb⟩
      exact h.exclusive (x:=cut p x) (p:=p) hx hy
    obtain ⟨j,hj,hz⟩ := h.private_cap (x:=cut p s) (p:=p) ha
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hz⟩
  have hh := closure_minimal hsub (hclosed.preimage (cut_cont p))
  rw [closure_Ioo hlu.ne] at hh
  have hn : p ∉ cut p '' Icc l u := by
    rintro ⟨s,_,e⟩
    have hh' := Complex.ext_iff.mp e
    simp only [cut] at hh'
    rcases hp with ⟨hx|hx,hy|hy⟩ <;> rw [hx,hy] at hh' <;> linarith [hh'.1,hh'.2]
  have hb := connected_cost (F := fun j : {j // (F j).origin = p} => F j.val)
    (a := fun _ => a) (isPreconnected_Icc.image _ (cut_cont p).continuousOn)
    (mem_image_of_mem _ (left_mem_Icc.mpr hlu.le)) (mem_image_of_mem _ (right_mem_Icc.mpr hlu.le))
    hn (fun j => j.property) (fun _ => h.pos.le)
    (fun _ hz => mem_iUnion.mp (show _ ∈ S from image_subset_iff.mpr hh hz))
  simpa using hd.trans hb

/-- Each occupied vertex of an optimal equal-aperture cover carries at least
half of the lights. This avoids the need to classify individual rays. -/
theorem Tight.vertex_load (h : Tight F a) (i : ι) :
    Fintype.card ι ≤ 2 * Fintype.card {j // (F j).origin = (F i).origin} := by
  have hp := h.vertex i
  obtain ⟨t,⟨ht,ht'⟩,hne,hc⟩ := h.cut_private i rfl
  have hh : π/4 ≤ (Fintype.card {j // (F j).origin = (F i).origin} : ℝ)*a := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact h.half_cost hp (by norm_num : (0:ℝ) < 1/2)
        (fun _ hs => ⟨⟨hs.1,by linarith [hs.2]⟩,hs.2.ne⟩) ⟨ht,hl⟩ hc (cut_angle hp (.inl rfl))
    · exact h.half_cost hp (by norm_num : (1:ℝ)/2 < 1)
        (fun _ hs => ⟨⟨by linarith [hs.1],hs.2⟩,hs.1.ne'⟩) ⟨hl,ht'⟩ hc
        (by rw [dist_comm]; exact cut_angle hp (.inr rfl))
  have he : (Fintype.card ι : ℝ) ≤ 2 * Fintype.card {j // (F j).origin = (F i).origin} := by
    apply le_of_mul_le_mul_right _ h.pos
    linarith [h.total]
  exact_mod_cast he

end ACMGI
