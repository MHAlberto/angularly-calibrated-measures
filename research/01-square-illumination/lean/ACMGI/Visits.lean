import Mathlib.Tactic.FinCases
import ACMGI.Sides
import ACMGI.Exit
import ACMGI.Opposite

/-! Theorem 5.9. Count visits to vertices by lights based elsewhere.
A light at the vertex itself does not count as a visit. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


abbrev Corners := Bool × Bool
def vertexPoint (v : Corners) : ℂ := ⟨side v.1,side v.2⟩

lemma vertex_in_square (v : Corners) : vertexPoint v ∈ Q := by
  obtain ⟨i,j⟩ := v
  cases i <;> cases j <;> simp [Q,vertexPoint,side]

lemma corners_span {u v : Corners} (h : u ≠ v) :
    Spans (vertexPoint u) (vertexPoint v) ∨ Spans (vertexPoint v) (vertexPoint u) := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all [Spans,vertexPoint,side]

variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ}

/-- If origins are distinct, a narrow light cannot be the only visitor
to its own apex. Closedness of the other caps is essential here. -/
theorem external_visit (hinj : Function.Injective (fun i => (F i).origin))
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i < π/2) (hc : Covers F a)
    {p : ℂ} (hp : p ∈ Q) :
    ∃ i, p ≠ (F i).origin ∧ p ∈ cap (F i) (a i) := by
  classical
  have inc (i) : region (F i) (a i) ⊆ cap (F i) (a i) :=
    region_cap (by linarith [hu i,pi_pos])
  obtain ⟨i,hi⟩ := hc p hp
  by_cases he : p = (F i).origin
  · let S := ⋃ j : {j // j ≠ i}, cap (F j.val) (a j.val)
    have hs : IsClosed S := isClosed_iUnion_of_finite fun j => closed_cap _ _
    have hcov (z) (hz : z ∈ Q) :
        (∃ _ : Unit, z ∈ region (F i) (a i)) ∨ z ∈ S := by
      obtain ⟨j,hj⟩ := hc z hz
      by_cases e : j = i
      · exact .inl ⟨(),e ▸ hj⟩
      exact .inr (mem_iUnion.mpr ⟨⟨j,e⟩,inc j hj⟩)
    obtain ⟨k,hk⟩ := other_side p.re
    obtain ⟨l,hl⟩ := other_side p.im
    obtain ⟨_,_,⟨U,_,hp',_,hsub,_⟩,_⟩ :=
      forced_exit (F := fun _ : Unit => F i) (a := fun _ => a i)
        hs hp (show p ≠ p+1 by simp) (fun _ => he.symm) (fun _ => ha i)
        (by simpa using hu i) hcov hk hl
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hsub hp')
    exact ⟨j.val,fun h => j.property (hinj (h.symm.trans he)),hj⟩
  exact ⟨i,he,inc i hi⟩

theorem four_visits (hinj : Function.Injective (fun i => (F i).origin))
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i < π/4) (hc : Covers F a) :
    4 ≤ Fintype.card ι := by
  have H (v) := external_visit hinj ha (fun i => by linarith [hu i,pi_pos]) hc
    (vertex_in_square v)
  choose g hg hcap using H
  have inj : Function.Injective g := by
    intro x y e
    by_contra h
    have h₁ := hg x
    have h₂ := hcap x
    rw [e] at h₁ h₂
    have hd := (cap_diameter h₂ (hcap y) h₁ (hg y)).trans_lt (hu (g y))
    have hq := (F (g y)).onBoundary.1
    rcases corners_span h with hxy | hyx
    · exact (not_le.mpr hd) (opposite_sides (vertex_in_square x) (vertex_in_square y) hq h₁ (hg y) hxy)
    · rw [dist_comm] at hd
      exact (not_le.mpr hd) (opposite_sides (vertex_in_square y) (vertex_in_square x) hq (hg y) h₁ hyx)
  simpa [Corners] using Fintype.card_le_of_injective g inj

def distinctPattern (n : ℕ) : Partition n where
  r := n
  m := fun _ => 1
  positive := fun _ => by decide
  sum_eq := by simp

lemma distinct_pattern_iff {n : ℕ} (G : Fin n → Light) :
    HasPattern (distinctPattern n) G ↔ Function.Injective (fun i => (G i).origin) := by
  constructor
  · rintro ⟨e,he⟩ i j hij
    obtain ⟨⟨u,x⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨v,y⟩,rfl⟩ := e.surjective j
    have eq : u = v := (he _ _).mp hij
    subst v
    have eq' : x = y := Subsingleton.elim (α := Fin 1) _ _
    rw [eq']
  · intro h
    let e : Indices (distinctPattern n) ≃ Fin n :=
      { toFun := fun x => x.1
        invFun := fun i => ⟨i,(0 : Fin 1)⟩
        left_inv := by
          rintro ⟨i,j⟩
          have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rw [this]
        right_inv := fun _ => rfl }
    exact ⟨e,fun i j => h.eq_iff⟩

private def triple (i : Fin 3) : Light :=
  if h : i.val < 2 then splitLight (k:=1) (by decide) ⟨i.val,h⟩ 0 else fan (0 : Fin 1)

theorem three_distinct_minimum :
    IsLeast (feasibleFor (distinctPattern 3)) (π/4) := by
  constructor
  · refine ⟨by positivity,by linarith [pi_pos],triple,(distinct_pattern_iff _).mpr ?_,?_⟩
    · intro i j e
      fin_cases i <;> fin_cases j <;>
        first | rfl | norm_num [triple,splitLight,fan,pole,Complex.ext_iff,Fin.ext_iff] at e
    · intro z hz
      obtain ⟨j,k,h⟩ := split_cover (k:=1) (by decide) hz
      refine ⟨⟨j.val,by omega⟩,?_⟩
      have ek : k = 0 := Subsingleton.elim _ _
      rw [ek,show optimum (2*1) = π/4 by norm_num [optimum]] at h
      unfold triple
      rw [dif_pos j.isLt]
      exact h
  · rintro t ⟨ha,_,G,hG,hc⟩
    by_contra! h
    have h4 := four_visits ((distinct_pattern_iff G).mp hG) (fun _ => ha) (fun _ => h) hc
    simp at h4

/-- Theorem 5.9, including attainment via three_distinct_minimum. -/
theorem three_distinct_optimum : alphaFor (distinctPattern 3) = π/4 :=
  three_distinct_minimum.csInf_eq

end ACMGI
