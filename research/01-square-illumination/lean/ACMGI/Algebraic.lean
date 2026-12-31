import ACMGI.Loads

/-! A real polynomial threshold formulation for every partition.
The coordinate model uses no angular variables or transcendental functions.
The inverse cosine is needed only to convert the final score to radians. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

def dot2 (v u : ℂ) := v.re*u.re + v.im*u.im

def ConeTest (c : ℝ) (u v : ℂ) : Prop :=
  0 ≤ dot2 v u ∧ c^2 * radiusSq v ≤ (dot2 v u)^2

/-- The points are indexed by blocks, while the axes are indexed by lamps. -/
def scores {n : ℕ} (L : Partition n) : Set ℝ :=
  {c | c ∈ Icc (0:ℝ) 1 ∧ ∃ (P : Fin L.r → ℂ) (U : Indices L → ℂ),
    (∀ j, P j ∈ boundary) ∧ Function.Injective P ∧ (∀ i, radiusSq (U i) = 1) ∧
      ∀ z ∈ Q, ∃ i : Indices L, ConeTest c (U i) (z-P i.1)}

lemma sq_radius (z : ℂ) : radiusSq z = ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  unfold radiusSq
  ring

lemma dot_angle (v u : ℂ) (hu : radiusSq u = 1) :
    dot2 v u = ‖v‖ * cos (dist (v.arg : Angle) (u.arg : Angle)) := by
  have he : ‖u‖ = 1 := by rw [sq_radius] at hu; nlinarith [norm_nonneg u]
  rw [dist_eq_norm,norm_principal,cos_abs,← Angle.coe_sub,Angle.cos_toReal,Angle.cos_coe,cos_sub]
  calc
    _ = (‖v‖*cos v.arg)*(‖u‖*cos u.arg)+(‖v‖*sin v.arg)*(‖u‖*sin u.arg) := by
      rw [Complex.norm_mul_cos_arg,Complex.norm_mul_cos_arg,
        Complex.norm_mul_sin_arg,Complex.norm_mul_sin_arg]; rfl
    _ = _ := by rw [he]; ring

lemma cone_iff {a : ℝ} (ha : a ∈ Icc 0 π) (u v : ℂ) (hu : radiusSq u = 1) :
    ConeTest (cos (a/2)) u v ↔ v = 0 ∨ dist (v.arg : Angle) (u.arg : Angle) ≤ a/2 := by
  by_cases hv : v = 0
  · simp [hv,ConeTest,dot2,radiusSq]
  let d := dist (v.arg : Angle) (u.arg : Angle)
  have hd : d ∈ Icc 0 π := by
    refine ⟨dist_nonneg,?_⟩
    unfold d
    rw [dist_eq_norm,norm_principal]
    exact Angle.abs_toReal_le_pi _
  have ht : a/2 ∈ Icc 0 π := ⟨by linarith [ha.1],by linarith [ha.2,pi_pos]⟩
  have hc : 0 ≤ cos (a/2) := cos_nonneg_of_mem_Icc ⟨by linarith [ha.1,pi_pos],by linarith [ha.2]⟩
  have hp := norm_pos_iff.mpr hv
  rw [or_iff_right hv,ConeTest,dot_angle v u hu,sq_radius,← mul_pow,mul_comm (cos (a/2))]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hh := (sq_le_sq₀ (mul_nonneg hp.le hc) h₁).mp h₂
    exact (strictAntiOn_cos.le_iff_ge ht hd).mp (le_of_mul_le_mul_left hh hp)
  intro h
  have hg := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hd.1 ht.2 h) hp.le
  have hn := (mul_nonneg hp.le hc).trans hg
  exact ⟨hn,(sq_le_sq₀ (mul_nonneg hp.le hc) hn).mpr hg⟩

lemma cone_cap {a : ℝ} (ha : a ∈ Icc 0 π) {u : ℂ} (hu : radiusSq u = 1)
    (f : Light) (he : axis f a = (u.arg : Angle)) (z : ℂ) :
    ConeTest (cos (a/2)) u (z-f.origin) ↔ z ∈ cap f a := by
  rw [cone_iff ha _ _ hu,sub_eq_zero]
  simp only [cap,mem_setOf_eq,he,bearing]

lemma axis_vector (θ : Angle) : ∃ u : ℂ, radiusSq u = 1 ∧ (u.arg : Angle) = θ := by
  refine ⟨_,?_,Complex.arg_cos_add_sin_mul_I_coe_angle θ⟩
  simp [radiusSq,Angle.cos_sq_add_sin_sq]

variable {n : ℕ} {L : Partition n} {a : ℝ}

theorem score_iff (ha : a ∈ Icc 0 π) :
    cos (a/2) ∈ scores L ↔ a ∈ feasibleFor L := by
  have hb : a ≤ 2*π := by linarith [ha.2,pi_pos]
  constructor
  · rintro ⟨_,P,U,hp,hi,hu,hc⟩
    let e : Indices L ≃ Fin n := Fintype.equivFinOfCardEq (index_count L)
    let G := fun i : Indices L => aimed (P i.1) (hp i.1) ((U i).arg : Angle) a
    refine ⟨ha.1,hb,fun j => G (e.symm j),⟨e,?_⟩,?_⟩
    · intro i j
      simp only [e.symm_apply_apply]
      exact hi.eq_iff
    intro z hz
    obtain ⟨i,h⟩ := hc z hz
    refine ⟨e i,?_⟩
    simp only [e.symm_apply_apply]
    exact cap_region hb hz ((cone_cap ha (hu i) (G i) (axis_aimed _ _ _ _) z).mp h)
  rintro ⟨_,_,F,⟨e,he⟩,hc⟩
  let rep := fun j => (⟨j,⟨0,L.positive j⟩⟩ : Indices L)
  let P := fun j => (F (e (rep j))).origin
  choose U hu hU using fun i => axis_vector (axis (F (e i)) a)
  refine ⟨⟨cos_nonneg_of_mem_Icc ⟨by linarith [ha.1,pi_pos],by linarith [ha.2]⟩,cos_le_one _⟩,
    P,U,fun j => (F _).onBoundary,fun x y h => (he (rep x) (rep y)).mp h,hu,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := hc z hz
  obtain ⟨i,rfl⟩ := e.surjective j
  refine ⟨i,?_⟩
  rw [show P i.1 = (F (e i)).origin from (he _ _).mpr rfl]
  exact (cone_cap ha (hu i) _ (hU i).symm z).mpr (region_cap hb hj)

theorem score_supremum (hn : 0 < n) (L : Partition n) :
    sSup (scores L) = cos (alphaFor L / 2) := by
  have hlow : 0 ≤ alphaFor L := (optimum_bounds hn).1.le.trans (pattern_lower hn L)
  have htop := (pattern_bounds hn L).2
  have hne : (scores L).Nonempty :=
    ⟨_,(score_iff (a:=π/2) ⟨by positivity,by linarith [pi_pos]⟩).mpr (feasible_right_angle hn L)⟩
  apply le_antisymm
  · apply csSup_le hne
    intro c hc
    have ht := hc.1
    have hu : 2 * arccos c ∈ Icc 0 π :=
      ⟨by linarith [arccos_nonneg c],by linarith [arccos_le_pi_div_two.mpr ht.1]⟩
    have he : cos (2 * arccos c / 2) = c := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_arccos (by linarith [ht.1]) ht.2]
    have hb : alphaFor L ≤ 2 * arccos c :=
      csInf_le (s:=feasibleFor L) ⟨0,fun _ h => h.1⟩ ((score_iff hu).mp (by rwa [he]))
    exact he.ge.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hu.2,pi_pos])
      (by linarith))
  obtain ⟨u,_,ht,hs⟩ := exists_seq_tendsto_sInf
    (show (feasibleFor L).Nonempty from ⟨_,feasible_right_angle hn L⟩) ⟨0,fun _ h => h.1⟩
  change Tendsto u atTop (𝓝 (alphaFor L)) at ht
  apply le_of_tendsto (continuous_cos.continuousAt.tendsto.comp (ht.div_const 2))
  filter_upwards [ht.eventually_lt_const (show alphaFor L < π by linarith [pi_pos])] with k hk
  exact le_csSup (s:=scores L) ⟨1,fun _ h => h.1.2⟩
    ((score_iff ⟨(hs k).1,hk.le⟩).mpr (hs k))

theorem alphaFor_formula (hn : 0 < n) (L : Partition n) :
    alphaFor L = 2 * arccos (sSup (scores L)) := by
  have hlow := (optimum_bounds hn).1.le.trans (pattern_lower hn L)
  rw [score_supremum hn,arccos_cos (by linarith) (by linarith [(pattern_bounds hn L).2,pi_pos])]
  ring

end ACMGI
