import ACMGI.Balanced
import ACMGI.Visits

/-! The half-sum criterion for labelled blocks and a bound from every split.
A split can be unbalanced. Redundant lights repeat directions at their own pole. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


variable {n k : ℕ}

/-- Number of lamps allocated to one pole. The labelling acts on entire blocks. -/
def loadAt (L : Partition n) (b : Fin L.r → Fin 2) (j : Fin 2) :=
  ∑ i, if b i = j then L.m i else 0

def HalfSplit (L : Partition n) : Prop :=
  ∃ b : Fin L.r → Fin 2, ∀ j, 2 * loadAt L b j = n

lemma load_total (L : Partition n) (b : Fin L.r → Fin 2) :
    loadAt L b 0 + loadAt L b 1 = n := by
  unfold loadAt
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ L.sum_eq
  apply Finset.sum_congr rfl
  intro i _
  have h : b i = 0 ∨ b i = 1 := by omega
  rcases h with h|h <;> simp [h]

lemma load_count (L : Partition n) (b : Fin L.r → Fin 2) (j : Fin 2) :
    Fintype.card {x : Indices L // b x.1 = j} = loadAt L b j := by
  rw [Fintype.card_subtype,Finset.card_filter]
  simp only [Indices,Fintype.sum_sigma,loadAt]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b i = j <;> simp [h]

theorem halfSplit_iff (L : Partition n) :
    HalfSplit L ↔ ∃ s : Finset (Fin L.r), 2 * (∑ i ∈ s, L.m i) = n := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨Finset.univ.filter (fun i => b i = 0),by rw [Finset.sum_filter]; exact hb 0⟩
  rintro ⟨s,hs⟩
  let b := fun i => if i ∈ s then (0 : Fin 2) else 1
  have hz : loadAt L b 0 = ∑ i ∈ s, L.m i := by
    unfold loadAt
    rw [← Finset.sum_filter]
    congr 1
    ext i
    by_cases h : i ∈ s <;> simp [b,h]
  refine ⟨b,fun j => ?_⟩
  have ht := load_total L b
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl|rfl <;> omega

/-- A surjection suffices. Extra lamps can repeat the first beam. -/
lemma onto_fin {α : Type} [Fintype α] (hk : 0 < k) (h : k ≤ Fintype.card α) :
    ∃ f : α → Fin k, Function.Surjective f := by
  let e := Fintype.equivFin α
  let f : α → Fin k := fun x => if ht : (e x).val < k then ⟨_,ht⟩ else ⟨0,hk⟩
  refine ⟨f,fun y => ⟨e.symm ⟨y.val,y.isLt.trans_le h⟩,?_⟩⟩
  simp [f,y.isLt]

theorem split_upper (L : Partition n) (b : Fin L.r → Fin 2)
    (hk : 0 < k) (h : ∀ j, k ≤ loadAt L b j) :
    alphaFor L ≤ optimum (2*k) := by
  have hs (j : Fin 2) := onto_fin (α := {x : Indices L // b x.1 = j}) hk
    (by rw [load_count]; exact h j)
  choose f hf using hs
  let F := fun i : Indices L => splitLight hk (b i.1) (f (b i.1) ⟨i,rfl⟩)
  refine cluster (optimum_bounds (by omega : 0 < 2*k)) F ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨⟨j,l⟩,hne,hc⟩ := split_shielded hk z hz
    obtain ⟨⟨i,rfl⟩,he⟩ := hf j l
    subst l
    exact ⟨i,hne,hc⟩
  · intro i
    change (pole (b i.1)).im = 0 ∨ (pole (b i.1)).im = 1
    unfold pole
    split <;> simp
  · intro i j
    change (pole (b i.1)).im = (pole (b j.1)).im → pole (b i.1) = pole (b j.1)
    unfold pole
    split_ifs <;> simp
  · intro i j he
    change pole (b i.1) = pole (b j.1)
    rw [he]

theorem halfSplit_optimum (hn : 0 < n) {L : Partition n} (hs : HalfSplit L) :
    alphaFor L = optimum n := by
  obtain ⟨b,h⟩ := hs
  have ht := h 0
  have hu := split_upper L b (k := loadAt L b 0) (by omega) (fun j => by have := h j; omega)
  rw [ht] at hu
  exact le_antisymm hu (pattern_lower hn L)

end ACMGI
