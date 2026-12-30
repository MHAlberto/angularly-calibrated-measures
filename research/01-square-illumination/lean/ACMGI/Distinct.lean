import ACMGI.Robust

/-! A spare light at the opposite corner makes a full fan robust.
Displace its sources to obtain pairwise distinct lights. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


private def farPoint : ℂ := ⟨1,1⟩

private lemma far_boundary : farPoint ∈ boundary := by simp [farPoint,boundary,Q]

private def shield (t : ℝ) := aimed farPoint far_boundary (bearing farPoint 0) t

private def protectedFan (n : ℕ) (i : Fin (n+1)) : Light :=
  Fin.cases (shield (optimum n)) fan i

theorem distinct_upper {n : ℕ} (hn : 0 < n) :
    alphaFor (distinctPattern (n+1)) ≤ optimum n := by
  let L := distinctPattern (n+1)
  let F := fun i : Indices L => protectedFan n i.1
  have h0 : F ⟨(0 : Fin (n+1)),(0 : Fin 1)⟩ = shield (optimum n) := rfl
  have hor (i) : (F i).origin = 0 ∨ (F i).origin = farPoint := by
    change (protectedFan n i.1).origin = 0 ∨ _
    have h (j : Fin (n+1)) : (protectedFan n j).origin = 0 ∨
        (protectedFan n j).origin = farPoint := by
      refine Fin.cases (Or.inr rfl) (fun j => ?_) j
      simp [protectedFan,fan]
    exact h i.1
  have ht := optimum_bounds hn
  refine cluster (L:=L) ht F ?_ ?_ ?_ ?_
  · intro z hz
    by_cases he : z = 0
    · subst z
      refine ⟨⟨(0 : Fin (n+1)),(0 : Fin 1)⟩,?_,?_⟩
      · change (0:ℂ) ≠ farPoint
        simp [farPoint,Complex.ext_iff]
      rw [h0]
      apply cap_region (by linarith [ht.2,pi_pos]) hz
      right
      unfold shield
      rw [axis_aimed]
      change dist (bearing farPoint 0) _ ≤ _
      rw [dist_self]
      linarith [ht.1]
    obtain ⟨i,hi⟩ := subdivision hn (quadrant hz)
    refine ⟨⟨i.succ,(0 : Fin 1)⟩,?_,?_⟩
    · simpa [F,protectedFan,fan] using he
    simp only [F,protectedFan,Fin.cases_succ]
    refine ⟨hz,Or.inr (Or.inl ?_)⟩
    change (z-0).arg ∈ Icc _ _
    rw [sub_zero]
    exact ⟨hi.1,le_min (Complex.arg_le_pi _) hi.2⟩
  · intro i
    rcases hor i with h|h <;> simp [h,farPoint]
  · intro i j
    rcases hor i with h|h <;> rcases hor j with g|g <;> simp [h,g,farPoint]
  · intro i j h
    unfold F
    rw [h]


theorem distinct_asymptotic :
    Tendsto (fun n : ℕ => (n:ℝ) * alphaFor (distinctPattern n)) atTop (𝓝 (π/2)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hlim : Tendsto (fun n : ℕ => π/2 + (π/2) * (n:ℝ)⁻¹) atTop (𝓝 (π/2)) := by
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
    simpa using (tendsto_const_nhds (x:=π/2)).add (h.const_mul (π/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n
    have hn : 0 < n+1 := by omega
    exact (product_eq hn).symm.le.trans
      (mul_le_mul_of_nonneg_left (pattern_lower hn _) (by positivity))
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_trans (mul_le_mul_of_nonneg_left (distinct_upper hn) (by positivity : (0:ℝ) ≤ ↑(n+1)))
  rw [Nat.cast_add,Nat.cast_one,add_mul,product_eq hn]
  unfold optimum
  apply le_of_eq
  ring

end ACMGI
