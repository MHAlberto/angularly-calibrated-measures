import ACMGI.Private

/-! Off the diagonals a vertex ray can meet each boundary ray of another
vertex at most once. Thus a disk chord covered by other vertices contains
a point strictly inside one of their caps. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

def along (p x : ℂ) (r : ℝ) : ℂ := p + (r:ℂ)*(x-p)

@[fun_prop] lemma along_cont (p x : ℂ) : Continuous (along p x) := by
  unfold along
  fun_prop

@[fun_prop] lemma along_map (p : ℂ) (r : ℝ) : Continuous (fun x => along p x r) := by
  unfold along
  fun_prop

lemma along_cap {f : Light} {x : ℂ} {r a : ℝ} (hr : 0 < r) (hx : x ∈ cap f a) :
    along f.origin x r ∈ cap f a := by
  rcases hx with he|hd
  · exact .inl (by simp [along,he])
  right
  unfold bearing
  rw [along,add_sub_cancel_left,Complex.arg_real_mul _ hr]
  exact hd

def transverse (p x q : ℂ) : Prop :=
  (x.re-p.re)*(q.im-p.im) ≠ (x.im-p.im)*(q.re-p.re)

lemma core_ne {z : ℂ} (hz : z ∈ core) (f : Light) : z ≠ f.origin := by
  rintro rfl
  exact (boundary_radii f.onBoundary).1.not_gt hz

lemma equal_bearing {u v : ℂ} (h : (u.arg : Angle) = (v.arg : Angle)) :
    u.re*v.im = u.im*v.re := by
  have h₁ := congrArg Angle.sin h
  have h₂ := congrArg Angle.cos h
  simp only [Angle.sin_coe,Angle.cos_coe] at h₁ h₂
  calc
    _ = (‖u‖*cos u.arg)*(‖v‖*sin v.arg) := by rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    _ = (‖u‖*sin u.arg)*(‖v‖*cos v.arg) := by rw [h₁,h₂]; ring
    _ = _ := by rw [Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg]

lemma bearing_inj {p x q : ℂ} (ht : transverse p x q) :
    Function.Injective (fun r => bearing q (along p x r)) := by
  intro r s h
  have he := equal_bearing h
  simp only [along,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at he
  have hz : (r-s)*((x.re-p.re)*(q.im-p.im)-(x.im-p.im)*(q.re-p.re)) = 0 := by
    linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ht))

lemma boundary_finite {p x : ℂ} {f : Light} (ht : transverse p x f.origin) (a : ℝ) :
    {r | dist (bearing f.origin (along p x r)) (axis f a) = a/2}.Finite := by
  let g := fun r => bearing f.origin (along p x r)
  have hs : ({axis f a + ((a/2 : ℝ) : Angle),axis f a + ((-(a/2) : ℝ) : Angle)} : Set Angle).Finite :=
    (finite_singleton _).insert _
  apply (hs.preimage (bearing_inj ht).injOn).subset
  intro r hr
  change dist (g r) (axis f a) = a/2 at hr
  rw [dist_eq_norm,norm_principal] at hr
  have he : g r = axis f a + (((g r - axis f a).toReal) : Angle) := by
    rw [Angle.coe_toReal,add_comm,sub_add_cancel]
  change g r = _ ∨ g r = _
  rcases le_total 0 (g r - axis f a).toReal with h|h
  · rw [abs_of_nonneg h] at hr
    exact .inl (by rwa [hr] at he)
  · rw [abs_of_nonpos h] at hr
    exact .inr (by rwa [show (g r - axis f a).toReal = -(a/2) by linarith] at he)

variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ℝ} {p : ℂ}

def outsideGroup (F : ι → Light) (a : ℝ) (p : ℂ) :=
  ⋃ i : {i // (F i).origin ≠ p}, cap (F i.val) a

lemma outside_closed (F : ι → Light) (a : ℝ) (p : ℂ) :
    IsClosed (outsideGroup F a p) := isClosed_iUnion_of_finite fun _ => closed_cap _ _

def privateRays (F : ι → Light) (a : ℝ) (p : ℂ) :=
  {x | ∃ r : ℝ, 0 < r ∧ along p x r ∈ core ∧ along p x r ∉ outsideGroup F a p}

def otherRays (F : ι → Light) (a : ℝ) (p : ℂ) :=
  {x | ∃ r : ℝ, 0 < r ∧ along p x r ∈ core ∧
    ∃ i, (F i).origin ≠ p ∧ along p x r ∈ interior (cap (F i) a)}

lemma private_open (F : ι → Light) (a : ℝ) (p : ℂ) : IsOpen (privateRays F a p) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r,hr,hx,hn⟩
  have h := (along_map p r).continuousAt (x := x)
  filter_upwards [h.eventually (core_open.mem_nhds hx),
    h.eventually ((outside_closed F a p).isOpen_compl.mem_nhds hn)] with y hy hn'
  exact ⟨r,hr,hy,hn'⟩

omit [Fintype ι] in
lemma other_open (F : ι → Light) (a : ℝ) (p : ℂ) : IsOpen (otherRays F a p) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r,hr,hx,i,hi,hu⟩
  have h := (along_map p r).continuousAt (x := x)
  filter_upwards [h.eventually (core_open.mem_nhds hx),
    h.eventually (isOpen_interior.mem_nhds hu)] with y hy hu'
  exact ⟨r,hr,hy,i,hi,hu'⟩

lemma Tight.private_cap (h : Tight F a) {x : ℂ} (hx : x ∈ privateRays F a p) :
    ∃ i, (F i).origin = p ∧ x ∈ cap (F i) a := by
  obtain ⟨r,hr,hx,hn⟩ := hx
  obtain ⟨i,hi⟩ := h.cover _ (core_square hx)
  have hc := region_cap (by linarith [h.top,pi_pos] : a ≤ 2*π) hi
  have he : (F i).origin = p := by
    by_contra hne
    exact hn (mem_iUnion.mpr ⟨⟨i,hne⟩,hc⟩)
  refine ⟨i,he,?_⟩
  have ht := along_cap (inv_pos.mpr hr) hc
  rwa [he,show along p (along p x r) r⁻¹ = x by
    unfold along; rw [add_sub_cancel_left,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hr.ne']
    simp] at ht

lemma Tight.exclusive (h : Tight F a) {x : ℂ} (hx : x ∈ privateRays F a p)
    (hy : x ∈ otherRays F a p) : False := by
  obtain ⟨r,hr,hc,i,hi,hu⟩ := hy
  let U := core ∩ interior (cap (F i) a) ∩ ((fun y => along p y r⁻¹) ⁻¹' privateRays F a p)
  have he : along p (along p x r) r⁻¹ = x := by
    unfold along
    rw [add_sub_cancel_left,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hr.ne']
    simp
  apply h.no_overlap i (U := U)
    ((core_open.inter isOpen_interior).inter ((private_open F a p).preimage (along_map p _)))
    ⟨along p x r,⟨hc,hu⟩,show along p (along p x r) r⁻¹ ∈ _ by rwa [he]⟩
    (fun _ hy => hy.1.1) (fun _ hy => interior_subset hy.1.2)
  intro y hy
  obtain ⟨j,hj,hcap⟩ := h.private_cap (show along p y r⁻¹ ∈ privateRays F a p from hy.2)
  have hn : j ≠ i := by rintro rfl; exact hi hj
  refine mem_iUnion.mpr ⟨⟨j,hn⟩,?_⟩
  have ht := along_cap hr hcap
  rwa [hj,show along p (along p y r⁻¹) r = y by
    unfold along; rw [add_sub_cancel_left,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne']
    simp] at ht

lemma dichotomy {x : ℂ} (hx : x ∈ core)
    (ht : ∀ i, (F i).origin ≠ p → transverse p x (F i).origin) :
    x ∈ privateRays F a p ∪ otherRays F a p := by
  let T := {i // (F i).origin ≠ p}
  let bad (i : T) := {r | dist (bearing (F i.val).origin (along p x r)) (axis (F i.val) a) = a/2}
  have hb : (⋃ i, bad i).Finite := finite_iUnion fun i => boundary_finite (ht i.val i.property) a
  have hn : Ioi (0:ℝ) ∩ along p x ⁻¹' core ∈ 𝓝 (1:ℝ) :=
    inter_mem (lt_mem_nhds zero_lt_one) ((along_cont p x).continuousAt
      (core_open.mem_nhds (by simpa [along] using hx : along p x 1 ∈ core)))
  obtain ⟨r,⟨hr,hx'⟩,hr'⟩ := (infinite_of_mem_nhds _ hn).exists_notMem_finite hb
  by_cases he : along p x r ∈ outsideGroup F a p
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    refine .inr ⟨r,hr,hx',i.val,i.property,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hn' := core_ne (show along p x r ∈ core from hx') (F i.val)
    have hd := (Or.resolve_left hi hn').lt_of_ne (fun e => hr' (mem_iUnion.mpr ⟨i,e⟩))
    filter_upwards [((bearing_continuous hn').dist continuousAt_const).eventually
      (gt_mem_nhds hd)] with y hy
    exact .inr hy.le
  exact .inl ⟨r,hr,hx',he⟩

end ACMGI
