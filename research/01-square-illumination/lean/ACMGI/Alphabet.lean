import ACMGI.Incidence

/-! A finite alphabet of origins and axes. A test is any subset of lamps
that can simultaneously miss one point of the square. No discretization
of the target is used. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

open scoped Classical

structure Alphabet where
  P : Finset ℂ
  U : Finset ℂ
  boundary_mem : ∀ p ∈ P, p ∈ boundary
  unit_mem : ∀ u ∈ U, radiusSq u = 1

namespace Alphabet

variable (A : Alphabet) {n : ℕ}

/-- Subsets whose lamps all miss the same point. -/
def Dark (c : ℝ) (D : Finset (A.P × A.U)) : Prop :=
  ∃ z ∈ Q, ∀ w ∈ D, ¬ ConeTest c w.2.val (z-w.1.val)

abbrev Tests (c : ℝ) := {D : Finset (A.P × A.U) // A.Dark c D}

def hit (c : ℝ) (p : A.P) (u : A.U) (t : A.Tests c) : Prop :=
  (p,u) ∉ t.val

def count (L : Partition n) (c : ℝ) : ℤ := countTable L (A.hit c)

/-- A polynomial sign test for the finite table itself. -/
theorem dark_test {c s : ℝ} (hs : 0 < s) (he : s^2+c^2=1) (D : Finset (A.P × A.U)) :
    A.Dark c D ↔ ∃ b : D → Bool,
      passes (fun w : D => violation s c w.val.1.val w.val.2.val (b w)) := by
  constructor
  · rintro ⟨z,hz,hm⟩
    choose b hb using fun w : D =>
      (misses_iff hs he _ _ _ (A.unit_mem _ w.val.2.property)).mp (hm w.val w.property)
    exact ⟨b,(eliminate_square _).mp ⟨z,hz,hb⟩⟩
  rintro ⟨b,hb⟩
  obtain ⟨z,hz,hm⟩ := (eliminate_square _).mpr hb
  refine ⟨z,hz,fun w hw => ?_⟩
  exact (misses_iff hs he _ _ _ (A.unit_mem _ w.2.property)).mpr ⟨b ⟨w,hw⟩,hm ⟨w,hw⟩⟩

theorem hits_iff (L : Partition n) (c : ℝ) (f : Fin L.r ↪ A.P) (g : Indices L → A.U) :
    Hits L (A.hit c) f g ↔
    ∀ z ∈ Q, ∃ i : Indices L, ConeTest c (g i).val (z-(f i.1).val) := by
  constructor
  · intro h z hz
    by_contra! hm
    let D := Finset.univ.image (fun i : Indices L => (f i.1,g i))
    have hd : A.Dark c D := by
      refine ⟨z,hz,fun w hw => ?_⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact hm i
    obtain ⟨i,hi⟩ := h ⟨D,hd⟩
    exact hi (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  intro h t
  obtain ⟨z,hz,hm⟩ := t.property
  obtain ⟨i,hi⟩ := h z hz
  exact ⟨i,fun he => hm _ he hi⟩

/-- Sampling is required for the placement coordinates only. -/
def CompleteAt (L : Partition n) (c : ℝ) : Prop :=
  c ∈ scores L → ∃ (p : Fin L.r → ℂ) (u : Indices L → ℂ),
    (∀ j, p j ∈ A.P) ∧ Function.Injective p ∧ (∀ i, u i ∈ A.U) ∧
    ∀ z ∈ Q, ∃ i : Indices L, ConeTest c (u i) (z-p i.1)

theorem count_iff (hn : 0 < n) {L : Partition n} {c : ℝ} (hc : c ∈ Icc 0 1)
    (ha : A.CompleteAt L c) : 0 < A.count L c ↔ certified L c := by
  rw [count,count_positive,certified_iff hn]
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨hc,fun j => (f j).val,fun i => (g i).val,
      fun j => A.boundary_mem _ (f j).property,
      fun _ _ he => f.injective (Subtype.ext he),fun i => A.unit_mem _ (g i).property,
      (A.hits_iff L c f g).mp h⟩
  intro h
  obtain ⟨p,u,hp,hi,hu,ht⟩ := ha h
  let f : Fin L.r ↪ A.P := ⟨fun j => ⟨p j,hp j⟩,fun _ _ he => hi (congrArg Subtype.val he)⟩
  let g := fun i => (⟨u i,hu i⟩ : A.U)
  exact ⟨f,g,(A.hits_iff L c f g).mpr ht⟩

end Alphabet
end ACMGI
