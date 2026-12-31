import ACMGI.Diamond
import ACMGI.NoFan

/-! Theorem 5.8. Necessity uses the multiplicities of an optimal limit.
It does not assume that infima in the prescribed family are attained. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

variable {n : ℕ} {L : Partition n}

lemma Labelled.separate {G : Indices L → Light} (h : Labelled L G) (hr : 1 < L.r) :
    ∃ i j, (G i).origin ≠ (G j).origin := by
  let u : Fin L.r := ⟨0,by omega⟩
  let v : Fin L.r := ⟨1,hr⟩
  refine ⟨⟨u,⟨0,L.positive u⟩⟩,⟨v,⟨0,L.positive v⟩⟩,?_⟩
  intro e
  have he : u = v := (h _ _).mp e
  exact Nat.zero_ne_one (congrArg Fin.val he)

lemma limit_blocks {G : ℕ → Indices L → Light} {b : ℕ → ℝ}
    {F : Indices L → Light} {a : ℝ} (h : Approaches G b F a)
    (hl : ∀ k, Labelled L (G k)) (i j : Indices L) (he : i.1 = j.1) :
    (F i).origin = (F j).origin := by
  exact tendsto_nhds_unique (h.points i)
    ((h.points j).congr' (Eventually.of_forall fun k => ((hl k i j).mpr he).symm))

theorem halfSplit_necessary (hn : 0 < n) (hr : 1 < L.r)
    (he : alphaFor L = optimum n) : HalfSplit L := by
  classical
  obtain ⟨G,b,F,hl,h⟩ := limiting_cover hn L
  rw [he] at h
  have ha := optimum_bounds hn
  have ht : Tight F (optimum n) := ⟨ha.1,ha.2,h.cover (by linarith [ha.2,pi_pos]),
    by rw [index_count,product_eq hn]⟩
  obtain ⟨i,_,_⟩ := (hl 0).separate hr
  obtain ⟨j,hj⟩ := h.no_fan ht (fun k => (hl k).separate hr) i
  let rep := fun u : Fin L.r => (⟨u,⟨0,L.positive u⟩⟩ : Indices L)
  let c := fun u => if (F (rep u)).origin = (F i).origin then (0 : Fin 2) else 1
  have eq (x : Indices L) : (F (rep x.1)).origin = (F x).origin := limit_blocks h hl _ _ rfl
  have lo : n ≤ 2 * loadAt L c 0 := by
    rw [← load_count]
    have hm := ht.vertex_load i
    rw [index_count] at hm
    refine hm.trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_mono _ _ ?_))
    intro x hx
    exact if_pos ((eq x).trans hx)
  have hi : n ≤ 2 * loadAt L c 1 := by
    rw [← load_count]
    have hm := ht.vertex_load j
    rw [index_count] at hm
    refine hm.trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_mono _ _ ?_))
    intro x hx
    exact if_neg (fun e => hj (((eq x).trans hx).symm.trans e))
  have hs := load_total L c
  refine ⟨c,fun u => ?_⟩
  have hu : u = 0 ∨ u = 1 := by omega
  rcases hu with rfl|rfl <;> omega

theorem balanced_criterion (hn : 0 < n) (hr : 1 < L.r) :
    alphaFor L = optimum n ↔ ∃ s : Finset (Fin L.r), 2 * (∑ i ∈ s, L.m i) = n :=
  Iff.trans ⟨halfSplit_necessary hn hr,halfSplit_optimum hn⟩ (halfSplit_iff L)

theorem strict_gap (hn : 0 < n) (hr : 1 < L.r) (hs : ¬ HalfSplit L) :
    optimum n < alphaFor L :=
  (pattern_lower hn L).lt_of_ne (fun h => hs (halfSplit_necessary hn hr h.symm))

theorem odd_gap (hn : 0 < n) (hr : 1 < L.r) (ho : Odd n) :
    optimum n < alphaFor L := by
  apply strict_gap hn hr
  rintro ⟨c,hc⟩
  obtain ⟨k,hk⟩ := ho
  have := hc 0
  omega

theorem all_partitions (hn : 0 < n) (L : Partition n) :
    alphaFor L = optimum n ↔ L.r = 1 ∨ ∃ s : Finset (Fin L.r), 2 * (∑ i ∈ s, L.m i) = n := by
  obtain ⟨i,_⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Indices L) by rwa [index_count])
  have hr := i.isLt
  by_cases h : L.r = 1
  · refine iff_of_true ?_ (.inl h)
    apply le_antisymm _ (pattern_lower hn L)
    apply csInf_le (s:=feasibleFor L) ⟨0,fun _ h => h.1⟩
    obtain ⟨ha,hb,F,⟨e,he⟩,hc⟩ := fan_feasible hn
    refine ⟨ha,hb,F,⟨Fintype.equivFinOfCardEq (index_count L),?_⟩,hc⟩
    intro x y
    have hor (u v : Fin n) : (F u).origin = (F v).origin := by
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      exact (he _ _).mpr (Subsingleton.elim (α:=Fin 1) _ _)
    exact iff_of_true (hor _ _) (Fin.ext (by omega))
  rw [or_iff_right h]
  exact balanced_criterion hn (by omega)

/-- With three or more actual origins the global optimum cannot be attained. -/
theorem no_attainment (hn : 0 < n) (hr : 2 < L.r) : optimum n ∉ feasibleFor L := by
  classical
  rintro ⟨_,_,F,⟨e,he⟩,hc⟩
  have ht : Tight F (optimum n) := ⟨(optimum_bounds hn).1,(optimum_bounds hn).2,hc,
    by rw [Fintype.card_fin,product_eq hn]⟩
  let x := fun j : Fin L.r => e ⟨j,⟨0,L.positive j⟩⟩
  have hh (u v : Fin L.r) (hu : u ≠ v) : (F (x u)).origin ≠ (F (x v)).origin :=
    fun h => hu ((he _ _).mp h)
  let i := x ⟨0,by omega⟩
  let j := x ⟨1,by omega⟩
  let k := x ⟨2,hr⟩
  have hij : (F j).origin ≠ (F i).origin := hh _ _ (by simp [Fin.ext_iff])
  have hki : (F k).origin ≠ (F i).origin := hh _ _ (by simp [Fin.ext_iff])
  have hkj : (F k).origin ≠ (F j).origin := hh _ _ (by simp [Fin.ext_iff])
  let A := fun u => (F u).origin = (F i).origin
  let B := fun u => (F u).origin = (F j).origin
  have hlt : Fintype.card {u // B u} < Fintype.card {u // ¬ A u} := by
    let f : {u // B u} → {u // ¬ A u} :=
      fun u => ⟨u.val,fun h => hij (u.property.symm.trans h)⟩
    apply Fintype.card_lt_of_injective_not_surjective f
    · exact fun _ _ h => Subtype.ext (congrArg (fun y : {u // ¬ A u} => y.val) h)
    intro hs
    obtain ⟨u,hu⟩ := hs ⟨k,hki⟩
    have h : u.val = k := congrArg Subtype.val hu
    exact hkj (h ▸ (show (F u.val).origin = (F j).origin from u.property))
  rw [Fintype.card_subtype_compl] at hlt
  have h₁ := ht.vertex_load i
  have h₂ := ht.vertex_load j
  unfold A B at hlt
  omega

end ACMGI
