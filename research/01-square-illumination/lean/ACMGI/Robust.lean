import ACMGI.Caps
import ACMGI.TwoOrigins
import ACMGI.Visits

/-! Robustness of a finite cover under simultaneous displacement of all
sources. The tube lemma supplies one displacement tolerance for the whole
square, including the two corners where the limiting sources coincide. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


variable {ι : Type} {n : ℕ}

def Shielded (F : ι → Light) (a : ℝ) : Prop :=
  ∀ z ∈ Q, ∃ i, z ≠ (F i).origin ∧ z ∈ region (F i) a

theorem robust {F : ι → Light} {a b : ℝ} (hc : Shielded F a)
    (hab : a < b) (hb : b ≤ 2*π) (P : ℝ → ι → ℂ)
    (hP : ∀ i, Continuous fun t => P t i) (h0 : ∀ i, P 0 i = (F i).origin) :
    ∀ᶠ t in 𝓝 0, ∀ z ∈ Q, ∃ i, dist (bearing (P t i) z) (axis (F i) a) < b/2 := by
  let U : Set (ℝ × ℂ) := {x | ∃ i, x.2 ≠ P x.1 i ∧
    dist (bearing (P x.1 i) x.2) (axis (F i) a) < b/2}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨i,hne,hd⟩
    have hg : Continuous (fun y : ℝ × ℂ => y.2-P y.1 i) :=
      continuous_snd.sub ((hP i).comp continuous_fst)
    have harg : ContinuousAt (fun y : ℝ × ℂ => bearing (P y.1 i) y.2) x :=
      (Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr hne)).comp
        (f:=fun y : ℝ × ℂ => y.2-P y.1 i) hg.continuousAt
    have hs : ContinuousAt (fun y : ℝ × ℂ =>
        dist (bearing (P y.1 i) y.2) (axis (F i) a)) x := harg.dist continuousAt_const
    filter_upwards [hg.continuousAt.eventually (eventually_ne_nhds (sub_ne_zero.mpr hne)),
      hs.eventually (gt_mem_nhds hd)] with y hy hy'
    exact ⟨i,sub_ne_zero.mp hy,hy'⟩
  have hin : ({0} : Set ℝ) ×ˢ Q ⊆ U := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = 0 at ht
    subst t
    obtain ⟨i,hi,h⟩ := hc z hz
    have h' := (region_cap (hab.le.trans hb) h).resolve_left hi
    refine ⟨i,?_,?_⟩ <;> simp only [h0]
    · exact hi
    · linarith
  obtain ⟨u,v,hu',_,h0',hv,hs⟩ := generalized_tube_lemma isCompact_singleton square_compact hu hin
  filter_upwards [hu'.mem_nhds (h0' (mem_singleton (0:ℝ)))] with t ht
  intro z hz
  obtain ⟨i,_,hd⟩ := hs (show (t,z) ∈ u ×ˢ v from ⟨ht,hv hz⟩)
  exact ⟨i,hd⟩

def drift {r : ℕ} (p : ℂ) (j : Fin r) (t : ℝ) : ℂ :=
  ⟨(1-t)*p.re+t*(j.val:ℝ)/r,p.im⟩

lemma drift_boundary {r : ℕ} (j : Fin r) {p : ℂ} (hp : p ∈ Q)
    (hy : p.im = 0 ∨ p.im = 1) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    drift p j t ∈ boundary := by
  have hr : (0:ℝ) < r := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hj : (j.val : ℝ) ≤ r := by exact_mod_cast j.isLt.le
  have ht' := ht.1
  have h₁ := sub_nonneg.mpr ht.2.le
  refine ⟨⟨?_,hp.2⟩,.inr (.inr hy)⟩
  change (1-t)*p.re+t*(j.val:ℝ)/r ∈ Icc 0 1
  have hd : t*(j.val:ℝ)/r ≤ t := (div_le_iff₀ hr).mpr
    (mul_le_mul_of_nonneg_left hj ht'.le)
  exact ⟨add_nonneg (mul_nonneg h₁ hp.1.1) (by positivity),
    by linarith [mul_le_of_le_one_right h₁ hp.1.2]⟩

lemma drift_continuous {r : ℕ} (p : ℂ) (j : Fin r) : Continuous (drift p j) := by
  have he : drift p j = fun t => (↑((1-t)*p.re+t*(j.val:ℝ)/r) : ℂ)+p.im*Complex.I := by
    funext t
    apply Complex.ext <;> simp [drift]
  rw [he]
  fun_prop

/-- Split coincident blocks by moving them along horizontal edges. -/
theorem cluster {L : Partition n} {a : ℝ} (ha : a ∈ Ioc 0 (π/2))
    (F : Indices L → Light) (hc : Shielded F a)
    (hy : ∀ i, (F i).origin.im = 0 ∨ (F i).origin.im = 1)
    (hrow : ∀ i j, (F i).origin.im = (F j).origin.im → (F i).origin = (F j).origin)
    (hblock : ∀ i j : Indices L, i.1 = j.1 → (F i).origin = (F j).origin) :
    alphaFor L ≤ a := by
  let P := fun t (i : Indices L) => drift (F i).origin i.1 t
  have h0 (i) : P 0 i = (F i).origin := by apply Complex.ext <;> simp [P,drift]
  apply le_of_forall_gt
  intro b hab
  obtain ⟨c,hac,hc'⟩ := exists_between (lt_min hab (by linarith [ha.2,pi_pos] : a < 2*π))
  have hu := (lt_min_iff.mp hc').2.le
  have hr := robust hc hac hu P (fun _ => drift_continuous _ _) h0
  have hrt : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ Q, ∃ i,
      dist (bearing (P t i) z) (axis (F i) a) < c/2 := hr.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hcov⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 from
    (eventually_mem_nhdsWithin.and
      ((gt_mem_nhds zero_lt_one : ∀ᶠ t : ℝ in 𝓝 0, t < 1).filter_mono nhdsWithin_le_nhds))).and hrt).exists
  have hp (i) : P t i ∈ boundary := drift_boundary i.1 (F i).onBoundary.1 (hy i) ht
  let G := fun i => aimed (P t i) (hp i) (axis (F i) a) c
  let e : Indices L ≃ Fin n := Fintype.equivFinOfCardEq (index_count L)
  refine lt_of_le_of_lt (csInf_le (s := feasibleFor L) ⟨0,fun _ h => h.1⟩
    (a:=c) ?_) (lt_min_iff.mp hc').1
  refine ⟨(ha.1.trans hac).le,hu,fun j => G (e.symm j),⟨e,?_⟩,?_⟩
  · intro i j
    simp only [e.symm_apply_apply]
    change P t i = P t j ↔ i.1 = j.1
    constructor
    · intro h
      have he := hrow i j (show (P t i).im = (P t j).im from congrArg Complex.im h)
      have hh := congrArg Complex.re h
      simp only [P,drift,he,add_right_inj] at hh
      have hr' : (0:ℝ) < L.r := by exact_mod_cast (Nat.zero_le _).trans_lt i.1.isLt
      have hj := mul_left_cancel₀ ht.1.ne' ((div_left_inj' hr'.ne').mp hh)
      exact Fin.ext (by exact_mod_cast hj)
    intro h
    unfold P
    rw [hblock i j h,h]
  · intro z hz
    obtain ⟨i,hi⟩ := hcov z hz
    refine ⟨e i,?_⟩
    simp only [e.symm_apply_apply]
    apply cap_region hu hz
    right
    unfold G
    rw [axis_aimed]
    exact hi.le

end ACMGI
