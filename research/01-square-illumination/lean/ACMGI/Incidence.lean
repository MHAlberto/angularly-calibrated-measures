import ACMGI.Selection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-! Count labelled covers on any finite incidence table. Each block chooses
a different row, and each of its lamps chooses a column independently.
The target set is finite but otherwise arbitrary. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

open scoped Classical

variable {P U T : Type} [Fintype P] [Fintype U] [Fintype T] {n : ℕ}

/-- The indicator that a lamp misses a test. -/
def miss (H : P → U → T → Prop) (p : P) (u : U) (t : T) : ℤ :=
  if H p u t then 0 else 1

/-- How many columns at p miss every test in S? -/
def available (H : P → U → T → Prop) (p : P) (S : Finset T) : ℤ :=
  ∑ u, ∏ t ∈ S, miss H p u t

/-- Inclusion-exclusion. The only occurrences of the block sizes in the
sum are the exponents. Equal-sized blocks retain their labels. -/
def countTable (L : Partition n) (H : P → U → T → Prop) : ℤ :=
  ∑ f : Fin L.r ↪ P, ∑ S : Finset T, (-1 : ℤ)^S.card *
    ∏ j, (available H (f j) S)^(L.m j)

def Hits (L : Partition n) (H : P → U → T → Prop) (f : Fin L.r ↪ P)
    (g : Indices L → U) : Prop :=
  ∀ t, ∃ i : Indices L, H (f i.1) (g i) t

omit [Fintype P] [Fintype T] in
lemma expand_choices (L : Partition n) (H : P → U → T → Prop) (f : Fin L.r ↪ P)
    (S : Finset T) :
    (∏ j, (available H (f j) S)^(L.m j)) =
      ∑ g : Indices L → U, ∏ t ∈ S, ∏ i : Indices L, miss H (f i.1) (g i) t := by
  let M := fun (i : Indices L) (u : U) => ∏ t ∈ S, miss H (f i.1) u t
  calc
    _ = ∏ i : Indices L, ∑ u, M i u := by
      rw [Fintype.prod_sigma]
      simp [M,available]
    _ = _ := by
      rw [Fintype.prod_sum M]
      exact Finset.sum_congr rfl fun g _ => Finset.prod_comm

omit [Fintype P] [Fintype U] in
lemma test_indicator (L : Partition n) (H : P → U → T → Prop) (f : Fin L.r ↪ P)
    (g : Indices L → U) :
    (∑ S : Finset T, (-1 : ℤ)^S.card * ∏ t ∈ S, ∏ i : Indices L, miss H (f i.1) (g i) t) =
    if Hits L H f g then (1 : ℤ) else 0 := by
  let m := fun t => ∏ i : Indices L, miss H (f i.1) (g i) t
  have he : (∏ t, (-1 * m t + 1)) =
      ∑ S : Finset T, (-1 : ℤ)^S.card * ∏ t ∈ S, m t := by
    rw [Fintype.prod_add]
    simp only [Finset.prod_mul_distrib,Finset.prod_const,one_pow,mul_one]
  change (∑ S : Finset T, (-1 : ℤ)^S.card * ∏ t ∈ S, m t) = _
  rw [← he]
  split
  · rename_i hc
    apply Finset.prod_eq_one
    intro t _
    obtain ⟨i,hi⟩ := hc t
    have hz : m t = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [miss,hi])
    simp [hz]
  rename_i hc
  unfold Hits at hc
  push Not at hc
  obtain ⟨t,ht⟩ := hc
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  have ho : m t = 1 := Finset.prod_eq_one fun i _ => by simp [miss,ht i]
  simp [ho]

theorem count_identity (L : Partition n) (H : P → U → T → Prop) :
    countTable L H = ∑ f : Fin L.r ↪ P, ∑ g : Indices L → U,
      if Hits L H f g then (1 : ℤ) else 0 := by
  unfold countTable
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [expand_choices L H f, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => test_indicator L H f g

theorem count_positive (L : Partition n) (H : P → U → T → Prop) :
    0 < countTable L H ↔ ∃ f g, Hits L H f g := by
  rw [count_identity]
  constructor
  · intro h
    by_contra! hn
    simp [hn] at h
  rintro ⟨f,g,hg⟩
  apply Finset.sum_pos'
  · intro x _
    exact Finset.sum_nonneg fun y _ => by split <;> norm_num
  refine ⟨f,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => by split <;> norm_num) ?_⟩
  exact ⟨g,Finset.mem_univ _,by simp [hg]⟩

end ACMGI
