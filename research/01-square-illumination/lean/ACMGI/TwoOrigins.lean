import ACMGI.Exit
import ACMGI.Sides
import ACMGI.Opposite

/-! The two-origin dichotomy and Theorem 5.5. The lower bound allows
unequal individual apertures. The minimizers use equal lights. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma absent {T : ℂ → Prop} {f : ℂ → ℝ}
    (h : ¬ ∃ x y, T x ∧ T y ∧ f x = 0 ∧ f y = 1) :
    ∃ i : Bool, ∀ x, T x → f x ≠ side i := by
  by_cases he : ∃ x, T x ∧ f x = 0
  · obtain ⟨x,hx,h0⟩ := he
    exact ⟨true,fun y hy h1 => h ⟨x,y,hx,hy,h0,h1⟩⟩
  exact ⟨false,fun x hx h0 => he ⟨x,hx,h0⟩⟩

theorem two_origin_bound {p q : ℂ} {F : ι → Light} {G : κ → Light}
    {a : ι → ℝ} {b : κ → ℝ} (hp : p ∈ Q) (hq : q ∈ Q) (hne : p ≠ q)
    (hf : ∀ i, (F i).origin = p) (hg : ∀ i, (G i).origin = q)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ z ∈ Q, (∃ i, z ∈ region (F i) (a i)) ∨ (∃ i, z ∈ region (G i) (b i))) :
    π/2 ≤ ∑ i, a i ∨ π/4 ≤ ∑ i, b i := by
  by_contra! h
  let S := ⋃ i, cap (G i) (b i)
  have hs : IsClosed S := isClosed_iUnion_of_finite fun i => closed_cap _ _
  have hs' (z) (hz : z ∈ Q) : (∃ i, z ∈ region (F i) (a i)) ∨ z ∈ S := by
    apply (hc z hz).imp_right
    rintro ⟨i,hi⟩
    have hu : b i ≤ ∑ j, b j :=
      Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i)
    exact mem_iUnion.mpr ⟨i,region_cap (by linarith [h.2,pi_pos]) hi⟩
  have step := fun {i j : Bool} (hi : p.re ≠ side i) (hj : p.im ≠ side j) =>
    forced_exit hs hp hne hf ha h.1 hs' hi hj
  let T := fun x => x ∈ Q ∧ Reach S p q x
  have tp : T p := by
    obtain ⟨i,hi⟩ := other_side p.re
    obtain ⟨j,hj⟩ := other_side p.im
    obtain ⟨_,_,⟨U,hU,hu,_,hsub,hq'⟩,_⟩ := step hi hj
    exact ⟨hp,U,hU,hu,hu,hsub,hq'⟩
  have noSpan : ∀ x y, T x → T y → Spans x y → False := by
    rintro x y ⟨hx,U,hU,hu,hx',hsu,hqu⟩ ⟨hy,V,hV,hv,hy',hsv,hqv⟩ he
    have hd := connected_cost (IsPreconnected.union p hu hv hU hV)
      (Or.inl hx') (Or.inr hy') (not_or.mpr ⟨hqu,hqv⟩) hg hb
      (fun _ hz => mem_iUnion.mp (union_subset hsu hsv hz))
    exact (not_le.mpr h.2) ((opposite_sides hx hy hq
      (fun e => hqu (e ▸ hx')) (fun e => hqv (e ▸ hy')) he).trans hd)
  obtain ⟨i,hi⟩ := absent (T := T) (f := Complex.re)
    (by rintro ⟨x,y,hx,hy,he⟩; exact noSpan x y hx hy (.inl he))
  obtain ⟨j,hj⟩ := absent (T := T) (f := Complex.im)
    (by rintro ⟨x,y,hx,hy,he⟩; exact noSpan x y hx hy (.inr he))
  obtain ⟨x,hx,hr,he⟩ := step (hi p tp) (hj p tp)
  exact he.elim (hi x ⟨hx,hr⟩) (hj x ⟨hx,hr⟩)

variable {m k : ℕ}

def twoBlocks (hm : 0 < m) (hk : 0 < k) : Partition (m+k) where
  r := 2
  m := fun j => if j = 0 then m else k
  positive := fun _ => by split <;> assumption
  sum_eq := by simp [Fin.sum_univ_two]

private lemma splitIndex (hm : 0 < m) (hk : 0 < k)
    (x : Indices (twoBlocks hm hk)) :
    (∃ i : Fin m, x = ⟨(0 : Fin 2),i⟩) ∨ (∃ j : Fin k, x = ⟨(1 : Fin 2),j⟩) := by
  rcases x with ⟨i,j⟩
  change Fin 2 at i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact Or.inl ⟨j,rfl⟩
  exact Or.inr ⟨j,rfl⟩

lemma pair_lower (hm : 0 < m) (hk : 0 < k) {t : ℝ} (ht : t ∈ feasibleFor (twoBlocks hm hk)) :
    min (optimum m) (optimum (2*k)) ≤ t := by
  obtain ⟨ha,_,L,⟨e,he⟩,hc⟩ := ht
  let f := fun i : Fin m => L (e ⟨(0 : Fin 2),i⟩)
  let g := fun j : Fin k => L (e ⟨(1 : Fin 2),j⟩)
  let x : Fin m := ⟨0,hm⟩
  let y : Fin k := ⟨0,hk⟩
  have hf (i) : (f i).origin = (f x).origin := (he _ _).mpr rfl
  have hg (j) : (g j).origin = (g y).origin := (he _ _).mpr rfl
  have hne : (f x).origin ≠ (g y).origin := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) ((he _ _).mp h)
  have hcov (z) (hz : z ∈ Q) :
      (∃ i, z ∈ region (f i) t) ∨ (∃ j, z ∈ region (g j) t) := by
    obtain ⟨l,hl⟩ := hc z hz
    obtain ⟨u,rfl⟩ := e.surjective l
    rcases splitIndex hm hk u with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact .inl ⟨i,hl⟩
    exact .inr ⟨j,hl⟩
  have h := two_origin_bound (a:=fun _ => t) (b:=fun _ => t)
    (f x).onBoundary.1 (g y).onBoundary.1 hne hf hg (fun _ => ha) (fun _ => ha) hcov
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rcases h with h|h
  · apply min_le_of_left_le
    unfold optimum
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply min_le_of_right_le
  unfold optimum
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma pair_construct (hm : 0 < m) (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioc 0 (π/2))
    (f : Fin m → Light) (g : Fin k → Light)
    {p q : ℂ} (hf : ∀ i, (f i).origin = p) (hg : ∀ j, (g j).origin = q)
    (hne : p ≠ q)
    (hc : ∀ z ∈ Q, (∃ i, z ∈ region (f i) t) ∨ (∃ j, z ∈ region (g j) t)) :
    t ∈ feasibleFor (twoBlocks hm hk) := by
  let L : Indices (twoBlocks hm hk) → Light := fun x =>
    if h : x.1 = (0 : Fin 2) then f ⟨x.2.val,by
      have hu := x.2.isLt
      simpa [twoBlocks,h] using hu⟩
    else g ⟨x.2.val,by
      have hu := x.2.isLt
      simpa [twoBlocks,h] using hu⟩
  have e₀ (i : Fin m) : L ⟨(0 : Fin 2),i⟩ = f i := by simp [L]
  have e₁ (j : Fin k) : L ⟨(1 : Fin 2),j⟩ = g j := by simp [L]
  let e : Indices (twoBlocks hm hk) ≃ Fin (m+k) := Fintype.equivFinOfCardEq (index_count _)
  refine ⟨ht.1.le,by linarith [ht.2,pi_pos],fun i => L (e.symm i),⟨e,?_⟩,?_⟩
  · intro x y
    simp only [e.symm_apply_apply]
    rcases splitIndex hm hk x with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases splitIndex hm hk y with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp [e₀,e₁,hf,hg,hne,Ne.symm hne]
  · intro z hz
    rcases hc z hz with ⟨i,hi⟩|⟨j,hj⟩
    · exact ⟨e ⟨(0 : Fin 2),i⟩,by simpa only [e.symm_apply_apply,e₀] using hi⟩
    exact ⟨e ⟨(1 : Fin 2),j⟩,by simpa only [e.symm_apply_apply,e₁] using hj⟩

theorem two_origin_minimum (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m) :
    IsLeast (feasibleFor (twoBlocks hm hk)) (min (optimum m) (optimum (2*k))) := by
  refine ⟨?_,fun _ ht => pair_lower hm hk ht⟩
  rcases le_total (optimum m) (optimum (2*k)) with h|h
  · rw [min_eq_left h]
    let g := fun _ : Fin k => splitLight hk 0 ⟨0,hk⟩
    apply pair_construct hm hk (optimum_bounds hm) fan g (p:=0) (q:=pole 0)
      (fun _ => rfl) (fun _ => rfl) (by simp [pole,Complex.ext_iff])
    intro z hz
    obtain ⟨i,hi⟩ := subdivision hm (quadrant hz)
    left
    refine ⟨i,hz, Or.inr (Or.inl ?_)⟩
    change (z-0).arg ∈ Icc _ _
    rw [sub_zero]
    exact ⟨hi.1,le_min (Complex.arg_le_pi _) hi.2⟩
  · rw [min_eq_right h]
    let f := fun i : Fin m => splitLight hk 0 (if h : i.val < k then ⟨i.val,h⟩ else ⟨0,hk⟩)
    apply pair_construct hm hk (optimum_bounds (by omega : 0 < 2*k)) f (splitLight hk 1)
      (p:=pole 0) (q:=pole 1) (fun _ => rfl) (fun _ => rfl) (by simp [pole,Complex.ext_iff])
    intro z hz
    obtain ⟨j,i,hi⟩ := split_cover hk hz
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · left
      refine ⟨Fin.castLE hkm i,?_⟩
      unfold f
      rw [dif_pos (show (Fin.castLE hkm i).val < k from i.isLt)]
      exact hi
    exact .inr ⟨i,hi⟩

/-- ACMGI-001, Theorem 5.5. The locations are free but must be distinct. -/
theorem two_origin_optimum (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m) :
    alphaFor (twoBlocks hm hk) = min (π/(2*m)) (π/(4*k)) := by
  rw [alphaFor,(two_origin_minimum hm hk hkm).csInf_eq]
  unfold optimum
  push_cast
  ring_nf

end ACMGI
