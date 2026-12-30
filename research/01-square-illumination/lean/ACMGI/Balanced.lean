import ACMGI.Robust

/-! Proposition 5.7. Exact infima by perturbation, including arbitrary
partitions admitting a balanced split. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


variable {k n : ℕ}

private lemma visit_pole (hk : 0 < k) (j : Fin 2) :
    ∃ u i, pole j ≠ (splitLight hk u i).origin ∧
      pole j ∈ region (splitLight hk u i) (optimum (2*k)) := by
  let S := ⋃ i : {u : Fin 2 × Fin k // u.1 ≠ j},
    cap (splitLight hk i.val.1 i.val.2) (optimum (2*k))
  have hs : IsClosed S := isClosed_iUnion_of_finite fun i => closed_cap _ _
  have ha := optimum_bounds (by omega : 0 < 2*k)
  have hu : optimum (2*k) ≤ 2*π := by linarith [ha.2,pi_pos]
  have hcov (z) (hz : z ∈ Q) :
      (∃ i, z ∈ region (splitLight hk j i) (optimum (2*k))) ∨ z ∈ S := by
    obtain ⟨u,i,h⟩ := split_cover hk hz
    by_cases he : u = j
    · exact .inl ⟨i,he ▸ h⟩
    exact .inr (mem_iUnion.mpr ⟨⟨(u,i),he⟩,region_cap hu h⟩)
  have hp : pole j ∈ Q := (splitLight hk j ⟨0,hk⟩).onBoundary.1
  obtain ⟨i,hi⟩ := other_side (pole j).re
  obtain ⟨l,hl⟩ := other_side (pole j).im
  have hsum : (∑ _ : Fin k, optimum (2*k)) < π/2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,half hk]
    linarith [product_eq hk, pi_pos]
  obtain ⟨_,_,⟨U,_,hj,_,hsub,_⟩,_⟩ :=
    forced_exit (F := splitLight hk j) (a := fun _ => optimum (2*k)) hs hp
      (show pole j ≠ pole j+1 by simp) (fun _ => rfl) (fun _ => ha.1.le) hsum hcov hi hl
  obtain ⟨⟨⟨u,i⟩,hne⟩,h⟩ := mem_iUnion.mp (hsub hj)
  refine ⟨u,i,?_,cap_region hu hp h⟩
  change pole j ≠ pole u
  change u ≠ j at hne
  unfold pole
  split_ifs <;> first | omega | norm_num [Complex.ext_iff]

theorem split_shielded (hk : 0 < k) :
    Shielded (fun x : Fin 2 × Fin k => splitLight hk x.1 x.2) (optimum (2*k)) := by
  intro z hz
  obtain ⟨j,i,h⟩ := split_cover hk hz
  by_cases he : z = pole j
  · subst z
    obtain ⟨u,l,hu,hl⟩ := visit_pole hk j
    exact ⟨(u,l),hu,hl⟩
  exact ⟨(j,i),he,h⟩

/-- Blocks are labelled by the two poles. The fiber size counts lights,
not locations. -/
def Balanced (L : Partition (2*k)) : Prop :=
  ∃ b : Fin L.r → Fin 2, ∀ j, (∑ i, if b i = j then L.m i else 0) = k

theorem balanced_allocation {L : Partition (2*k)} (h : Balanced L) :
    ∃ e : Indices L ≃ Fin 2 × Fin k, ∀ i j : Indices L, i.1 = j.1 → (e i).1 = (e j).1 := by
  classical
  obtain ⟨b,hb⟩ := h
  let g : Indices L → Fin 2 := fun i => b i.1
  have count (j) : Fintype.card {x // g x = j} = k := by
    rw [Fintype.card_subtype,Finset.card_filter]
    simp only [Indices, Fintype.sum_sigma,g]
    refine Eq.trans ?_ (hb j)
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b i = j <;> simp [h]
  let e := fun j => Fintype.equivFinOfCardEq (count j)
  let u : Indices L ≃ Fin 2 × Fin k := ((Equiv.sigmaFiberEquiv g).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaEquivProd _ _)
  refine ⟨u,fun i j he => ?_⟩
  change b i.1 = b j.1
  rw [he]

theorem balanced_infimum (hk : 0 < k) {L : Partition (2*k)} (h : Balanced L) :
    alphaFor L = optimum (2*k) := by
  have hn : 0 < 2*k := by omega
  obtain ⟨e,he⟩ := balanced_allocation h
  let F := fun i => splitLight hk (e i).1 (e i).2
  refine le_antisymm (cluster (optimum_bounds hn) F ?_ ?_ ?_ ?_) (pattern_lower hn L)
  · intro z hz
    obtain ⟨u,hu,hu'⟩ := split_shielded hk z hz
    obtain ⟨i,rfl⟩ := e.surjective u
    exact ⟨i,hu,hu'⟩
  · intro i
    change (pole (e i).1).im = 0 ∨ (pole (e i).1).im = 1
    unfold pole
    split <;> simp
  · intro i j
    change (pole (e i).1).im = (pole (e j).1).im → pole (e i).1 = pole (e j).1
    unfold pole
    split_ifs <;> simp
  · intro i j h
    change pole (e i).1 = pole (e j).1
    rw [he i j h]

end ACMGI
