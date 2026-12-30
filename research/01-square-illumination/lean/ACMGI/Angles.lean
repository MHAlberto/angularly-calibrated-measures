import ACMGI.Square

/-! Angular distance on the circle avoids a discontinuity at the negative real axis.
The closed cap model is used only for lower bounds, so inclusion suffices. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI


def bearing (p x : ℂ) : Angle := ((x-p).arg : Angle)

lemma bearing_continuous {p x : ℂ} (hx : x ≠ p) : ContinuousAt (bearing p) x :=
  (Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr hx)).comp (f := fun z : ℂ => z-p)
    (continuousAt_id.sub continuousAt_const)

lemma angle_norm {x : ℝ} (h : |x| ≤ π) : ‖(x : Angle)‖ = |x| := by
  change ‖(x : AddCircle (2*π))‖ = _
  apply (AddCircle.norm_coe_eq_abs_iff _ (by positivity)).mpr
  rw [abs_of_pos (by positivity : 0 < 2*π)]
  linarith

lemma norm_principal (θ : Angle) : ‖θ‖ = |θ.toReal| := by
  simpa only [Angle.coe_toReal] using angle_norm (Angle.abs_toReal_le_pi θ)

def axis (f : Light) (a : ℝ) : Angle := ((f.start+a/2 : ℝ) : Angle)

def cap (f : Light) (a : ℝ) : Set ℂ :=
  {x | x = f.origin ∨ dist (bearing f.origin x) (axis f a) ≤ a/2}

lemma region_cap {f : Light} {a : ℝ} (ha : a ≤ 2*π) : region f a ⊆ cap f a := by
  rintro z ⟨_,hz|hz⟩
  · exact Or.inl hz
  right
  have aux : ∃ t ∈ Icc f.start (f.start+a), bearing f.origin z = (t : Angle) := by
    rcases hz with ⟨l,u⟩ | ⟨l,u⟩
    · exact ⟨_,⟨l, (le_min_iff.mp u).2⟩,rfl⟩
    · refine ⟨(z-f.origin).arg+2*π,⟨by linarith [f.start_range.2],by linarith⟩,?_⟩
      rw [Angle.coe_add, Angle.coe_two_pi, add_zero]
      rfl
  obtain ⟨t,⟨hl,hu⟩,he⟩ := aux
  have hh : |t-(f.start+a/2)| ≤ a/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold axis
  rw [he,dist_eq_norm,← Angle.coe_sub,angle_norm (hh.trans (by linarith))]
  exact hh

lemma closed_cap (f : Light) (a : ℝ) : IsClosed (cap f a) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : x ≠ f.origin ∧ a/2 < dist (bearing f.origin x) (axis f a) := by
    simpa [cap,not_or] using hx
  filter_upwards [eventually_ne_nhds h.1,
    ((bearing_continuous h.1).dist continuousAt_const).eventually (lt_mem_nhds h.2)]
    with y hy hy'
  exact fun hm => (not_le.mpr hy') (Or.resolve_left hm hy)

lemma cap_diameter {f : Light} {a : ℝ} {x y : ℂ}
    (hx : x ∈ cap f a) (hy : y ∈ cap f a) (h : x ≠ f.origin) (g : y ≠ f.origin) :
    dist (bearing f.origin x) (bearing f.origin y) ≤ a := by
  have h₁ := Or.resolve_left hx h
  have h₂ := Or.resolve_left hy g
  linarith [dist_triangle_right (bearing f.origin x) (bearing f.origin y) (axis f a)]

/-- An interval cover of real numbers pays at least the length of its target. -/
lemma interval_cost {ι : Type} [Fintype ι] {l u : ℝ} (c a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ t ∈ Icc l u, ∃ i, |t-c i| ≤ a i/2) :
    u-l ≤ ∑ i, a i := by
  let J := fun i => Icc (c i-a i/2) (c i+a i/2)
  have hs : Icc l u ⊆ ⋃ i, J i := by
    intro t ht
    obtain ⟨i,hi⟩ := hc t ht
    obtain ⟨hl,hu⟩ := abs_le.mp hi
    exact mem_iUnion.mpr ⟨i,by exact ⟨by linarith,by linarith⟩⟩
  have h := (measure_mono (μ := volume) hs).trans (measure_iUnion_fintype_le volume J)
  have hJ (i) : volume (J i) = ENNReal.ofReal (a i) := by
    unfold J
    rw [Real.volume_Icc,show c i+a i/2-(c i-a i/2) = a i by ring]
  simp_rw [hJ] at h
  rw [Real.volume_Icc,← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ha i)).mp h

/-- Angular diameter of a connected target from a common apex. Project onto
distance from one endpoint and use the intermediate value theorem. -/
theorem connected_cost {ι : Type} [Fintype ι] {F : ι → Light} {a : ι → ℝ}
    {q x y : ℂ} {S : Set ℂ} (hS : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S)
    (hq : q ∉ S) (hf : ∀ i, (F i).origin = q) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ z ∈ S, ∃ i, z ∈ cap (F i) (a i)) :
    dist (bearing q x) (bearing q y) ≤ ∑ i, a i := by
  let g := fun z => dist (bearing q z) (bearing q x)
  have hg : ContinuousOn g S := fun z hz =>
    (show ContinuousAt g z from (bearing_continuous (show z ≠ q from fun e => hq (e ▸ hz))).dist
      continuousAt_const).continuousWithinAt
  have h : g y - g x ≤ ∑ i, a i := by
    apply interval_cost (fun i => dist (axis (F i) (a i)) (bearing q x)) a ha
    intro t ht
    obtain ⟨z,hz,rfl⟩ := hS.intermediate_value hx hy hg ht
    obtain ⟨i,hi⟩ := hc z hz
    have hn : z ≠ (F i).origin := by rw [hf]; exact fun e => hq (e ▸ hz)
    have hu := Or.resolve_left hi hn
    rw [hf] at hu
    exact ⟨i,(abs_dist_sub_le _ _ _).trans hu⟩
  simpa [g,dist_comm] using h

end ACMGI
