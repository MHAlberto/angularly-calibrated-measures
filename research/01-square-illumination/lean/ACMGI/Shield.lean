import ACMGI.Loads

/-! A whole block can shield a displaced fan. This works for arbitrary
multiplicities, even when there is no singleton in the partition. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

variable {n : ℕ}

theorem shield_upper (L : Partition n) (b : Fin L.r → Fin 2)
    (h₀ : 0 < loadAt L b 0) (h₁ : 0 < loadAt L b 1) :
    alphaFor L ≤ optimum (loadAt L b 0) := by
  classical
  let k := loadAt L b 0
  let p : ℂ := ⟨1,1⟩
  have hp : p ∈ boundary := by simp [p,boundary,Q]
  let lamp := aimed p hp (bearing p 0) (optimum k)
  let T := {i : Indices L // b i.1 = 0}
  let e : T ≃ Fin k := Fintype.equivFinOfCardEq (load_count L b 0)
  let F := fun i : Indices L => if h : b i.1 = 0 then fan (e ⟨i,h⟩) else lamp
  have hor (i : Indices L) : (F i).origin = if b i.1 = 0 then 0 else p := by
    unfold F
    split <;> rfl
  have ht := optimum_bounds h₀
  refine cluster (L:=L) ht F ?_ ?_ ?_ ?_
  · intro z hz
    by_cases he : z = 0
    · subst z
      rw [← load_count] at h₁
      obtain ⟨⟨i,hi⟩⟩ := Fintype.card_pos_iff.mp h₁
      refine ⟨i,?_,?_⟩
      · rw [hor,hi,if_neg (by decide : (1:Fin 2) ≠ 0)]
        simp [p,Complex.ext_iff]
      rw [show F i = lamp from dif_neg (by rw [hi]; decide)]
      apply cap_region (by linarith [ht.2,pi_pos]) hz
      right
      unfold lamp
      rw [axis_aimed]
      change dist (bearing p 0) (bearing p 0) ≤ _
      rw [dist_self]
      linarith [ht.1]
    obtain ⟨j,hj⟩ := subdivision h₀ (quadrant hz)
    obtain ⟨⟨i,hi⟩,hu⟩ := e.surjective j
    have hf : F i = fan j := by
      unfold F
      rw [dif_pos hi,hu]
    refine ⟨i,by rw [hf]; exact he,?_⟩
    rw [hf]
    refine ⟨hz,Or.inr (Or.inl ?_)⟩
    change (z-0).arg ∈ Icc _ _
    rw [sub_zero]
    exact ⟨hj.1,le_min (Complex.arg_le_pi _) hj.2⟩
  · intro i
    rw [hor]
    split <;> simp [p]
  · intro i j
    rw [hor,hor]
    split_ifs <;> simp [p]
  · intro i j h
    rw [hor,hor,h]

theorem reserve_block (L : Partition n) (j : Fin L.r) (hj : L.m j < n) :
    alphaFor L ≤ optimum (n-L.m j) := by
  let b := fun i => if i = j then (1:Fin 2) else 0
  have h₁ : loadAt L b 1 = L.m j := by simp [loadAt,b]
  have ht := load_total L b
  have he : loadAt L b 0 = n - L.m j := by omega
  rw [← he]
  exact shield_upper L b (by omega) (by rw [h₁]; exact L.positive j)

end ACMGI
