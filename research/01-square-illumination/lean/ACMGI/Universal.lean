import ACMGI.Projection

/-! Universal finite coverage criterion. For each lamp an unlit point
violates at least one supporting half-plane. Choose one such violation per
lamp and eliminate the two point coordinates with Projection. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

def det2 (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re

lemma lagrange2 {u : ℂ} (hu : radiusSq u = 1) (v : ℂ) :
    (dot2 v u)^2 + (det2 u v)^2 = radiusSq v := by
  calc
    _ = radiusSq u * radiusSq v := by unfold dot2 det2 radiusSq; ring
    _ = _ := by rw [hu,one_mul]

lemma support_test {s c : ℝ} (hs : 0 < s) (he : s^2+c^2=1)
    {u : ℂ} (hu : radiusSq u = 1) (v : ℂ) :
    ConeTest c u v ↔ |c*det2 u v| ≤ s*dot2 v u := by
  have eq : (s*dot2 v u)^2-(c*det2 u v)^2 = (dot2 v u)^2-c^2*radiusSq v := by
    rw [← lagrange2 hu v,mul_pow s,show s^2 = 1-c^2 by linarith]
    ring
  constructor
  · rintro ⟨hd,h⟩
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hs.le hd)).mp
    rw [sq_abs]
    linarith
  intro h
  have hn := (abs_nonneg _).trans h
  have ht := (sq_le_sq₀ (abs_nonneg _) hn).mpr h
  rw [sq_abs] at ht
  exact ⟨nonneg_of_mul_nonneg_right hn hs,by linarith⟩

/-- Positive values witness a strict violation on one selected side. -/
def violation (s c : ℝ) (p u : ℂ) (side : Bool) : Form :=
  let t := if side then c else -c
  let a := -t*u.im-s*u.re
  let b := t*u.re-s*u.im
  ⟨a,b,-a*p.re-b*p.im⟩

lemma misses_iff {s c : ℝ} (hs : 0 < s) (he : s^2+c^2=1)
    (p u z : ℂ) (hu : radiusSq u = 1) :
    ¬ ConeTest c u (z-p) ↔ ∃ b, 0 < (violation s c p u b).value z := by
  have h (b : Bool) : (violation s c p u b).value z =
      (if b then c else -c)*det2 u (z-p)-s*dot2 (z-p) u := by
    simp only [Form.value,violation,det2,dot2,Complex.sub_re,Complex.sub_im]; ring
  rw [support_test hs he hu,abs_le,not_and_or]
  constructor
  · rintro (hl|hr)
    · exact ⟨false,by rw [h]; simp only [Bool.false_eq_true,if_false]; linarith⟩
    exact ⟨true,by rw [h]; simp only [if_true]; linarith⟩
  rintro ⟨b,hb⟩
  rw [h] at hb
  cases b <;> simp at hb
  · left; linarith
  right; linarith

variable {n : ℕ} {L : Partition n}

/-- Only discrete side assignments are universally quantified. -/
def certified (L : Partition n) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ (s : ℝ) (P : Fin L.r → ℂ) (U : Indices L → ℂ),
    0 < s ∧ s^2+c^2=1 ∧ (∀ j, P j ∈ boundary) ∧ Function.Injective P ∧
    (∀ i, radiusSq (U i) = 1) ∧
    ∀ b : Indices L → Bool, ¬ passes (fun i => violation s c (P i.1) (U i) (b i))

theorem finite_cover_test {c s : ℝ} (hs : 0 < s) (he : s^2+c^2=1)
    (P : Fin L.r → ℂ) (U : Indices L → ℂ) (hu : ∀ i, radiusSq (U i) = 1) :
    (∀ z ∈ Q, ∃ i : Indices L, ConeTest c (U i) (z-P i.1)) ↔
    ∀ b : Indices L → Bool, ¬ passes (fun i => violation s c (P i.1) (U i) (b i)) := by
  constructor
  · intro hc b hb
    obtain ⟨z,hz,h⟩ := (eliminate_square _).mpr hb
    obtain ⟨i,hi⟩ := hc z hz
    exact (misses_iff hs he _ _ _ (hu i)).mpr ⟨b i,h i⟩ hi
  intro hc z hz
  by_contra! h
  choose b hb using fun i => (misses_iff hs he _ _ _ (hu i)).mp (h i)
  exact hc b ((eliminate_square _).mp ⟨z,hz,hb⟩)

lemma score_lt_one (hn : 0 < n) (L : Partition n) : sSup (scores L) < 1 := by
  rw [score_supremum hn]
  have ha := (optimum_bounds hn).1.trans_le (pattern_lower hn L)
  have hb := (pattern_bounds hn L).2
  have hc := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le)
    (show alphaFor L / 2 ∈ Icc 0 π from ⟨by linarith,by linarith [pi_pos]⟩)
    (by linarith : 0 < alphaFor L / 2)
  rwa [cos_zero] at hc

lemma certified_iff (hn : 0 < n) (L : Partition n) (c : ℝ) :
    certified L c ↔ c ∈ scores L := by
  constructor
  · rintro ⟨hc,s,P,U,hs,he,hp,hi,hu,h⟩
    exact ⟨⟨hc,by nlinarith [sq_nonneg s]⟩,P,U,hp,hi,hu,
      (finite_cover_test (L:=L) hs he P U hu).mpr h⟩
  intro h
  have ht := (le_csSup (s:=scores L) ⟨1,fun _ h => h.1.2⟩ h).trans_lt (score_lt_one hn L)
  obtain ⟨⟨hc,_⟩,P,U,hp,hi,hu,h⟩ := h
  have hd : 0 < 1-c^2 := by nlinarith
  have he : (√(1-c^2))^2+c^2 = 1 := by rw [sq_sqrt hd.le]; ring
  exact ⟨hc,_,P,U,sqrt_pos.mpr hd,he,hp,hi,hu,
    (finite_cover_test (L:=L) (sqrt_pos.mpr hd) he P U hu).mp h⟩

/-- The endpoint, without a presumption of attainment. -/
def threshold (L : Partition n) := sSup {c | certified L c}

theorem universal_partition (hn : 0 < n) (L : Partition n) :
    0 < threshold L ∧ threshold L < 1 ∧
    alphaFor L = 2 * arccos (threshold L) ∧
    (alphaFor L ∈ feasibleFor L ↔ certified L (threshold L)) ∧
    ∀ c : ℝ, 0 ≤ c → c ≠ threshold L → (certified L c ↔ c < threshold L) := by
  have he : threshold L = sSup (scores L) :=
    congrArg sSup (Set.ext (fun c => certified_iff hn L c))
  rw [he]
  have ha := (optimum_bounds hn).1.trans_le (pattern_lower hn L)
  have hb := (pattern_bounds hn L).2
  have ht : 0 < sSup (scores L) := by
    rw [score_supremum hn]
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  refine ⟨ht,score_lt_one hn L,alphaFor_formula hn L,?_,?_⟩
  · rw [certified_iff hn,score_supremum hn]
    exact (score_iff ⟨ha.le,by linarith [pi_pos]⟩).symm
  intro c hc hne
  rw [certified_iff hn]
  constructor
  · intro h
    exact (le_csSup (s:=scores L) ⟨1,fun _ h => h.1.2⟩ h).lt_of_ne hne
  intro h
  obtain ⟨d,hd,hcd⟩ := exists_lt_of_lt_csSup
    (show (scores L).Nonempty from ⟨_,(score_iff (a:=π/2)
      ⟨by positivity,by linarith [pi_pos]⟩).mpr (feasible_right_angle hn L)⟩) h
  obtain ⟨hd,P,U,hp,hi,hu,hcov⟩ := hd
  refine ⟨⟨hc,hcd.le.trans hd.2⟩,P,U,hp,hi,hu,fun z hz => ?_⟩
  obtain ⟨i,hi',hbound⟩ := hcov z hz
  refine ⟨i,hi',le_trans ?_ hbound⟩
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hc hd.1).mpr hcd.le)
    (by unfold radiusSq; positivity)

end ACMGI
