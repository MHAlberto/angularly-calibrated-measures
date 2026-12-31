import ACMGI.Algebraic

/-! Eliminate one closed unit coordinate from a finite family of strict
affine inequalities. Strictness is essential because beam edges are lit. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

variable {I : Type} [Fintype I]

/-- Simultaneous positivity at a common point of the unit interval. -/
def compatible (a b : I → ℝ) : Prop :=
  (∀ i, 0 < b i + max (a i) 0) ∧
  ∀ i j, 0 < a i → a j < 0 → 0 < a i*b j-a j*b i

theorem eliminate_unit (a b : I → ℝ) :
    (∃ x ∈ Icc (0:ℝ) 1, ∀ i, 0 < a i*x+b i) ↔ compatible a b := by
  classical
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,h⟩
    constructor
    · intro i
      rcases le_total (a i) 0 with hi|hi
      · rw [max_eq_right hi]
        linarith [h i,mul_nonpos_of_nonpos_of_nonneg hi hx]
      rw [max_eq_left hi]
      linarith [h i,mul_le_of_le_one_right hi hx']
    intro i j hi hj
    linarith only [mul_pos hi (h j),mul_neg_of_neg_of_pos hj (h i)]
  rintro ⟨h₁,h₂⟩
  let lo := fun i : Option I => match i with
    | none => (0:ℝ)
    | some k => if 0 < a k then -b k / a k else 0
  let hi := fun i : Option I => match i with
    | none => (1:ℝ)
    | some k => if a k < 0 then -b k / a k else 1
  have low (i) : lo i < 1 := by
    cases i with
    | none => exact zero_lt_one
    | some i =>
      simp only [lo]
      split
      · rename_i ha
        have h := h₁ i
        rw [max_eq_left ha.le] at h
        exact (div_lt_iff₀ ha).mpr (by linarith)
      exact zero_lt_one
  have high (j) : 0 < hi j := by
    cases j with
    | none => exact zero_lt_one
    | some j =>
      simp only [hi]
      split
      · rename_i ha
        have h := h₁ j
        rw [max_eq_right ha.le] at h
        exact div_pos_of_neg_of_neg (by linarith) ha
      exact zero_lt_one
  have sep (i j) : lo i < hi j := by
    cases i with
    | none => exact high j
    | some i =>
      by_cases ha : 0 < a i
      · cases j with
        | none => exact low (some i)
        | some j =>
          by_cases hb : a j < 0
          · simp only [lo,hi,if_pos ha,if_pos hb]
            rw [div_lt_iff₀ ha,mul_comm _ (a i),← mul_div_assoc,lt_div_iff_of_neg hb]
            linarith only [h₂ i j ha hb]
          simpa [hi,hb] using low (some i)
      simpa [lo,ha] using high j
  obtain ⟨i,_,hlo⟩ := Finset.exists_max_image Finset.univ lo Finset.univ_nonempty
  obtain ⟨j,_,hhi⟩ := Finset.exists_min_image Finset.univ hi Finset.univ_nonempty
  obtain ⟨x,hx,hy⟩ := exists_between (sep i j)
  have hL (u) := (hlo u (Finset.mem_univ _)).trans_lt hx
  have hU (u) := hy.trans_le (hhi u (Finset.mem_univ _))
  refine ⟨x,⟨(hL none).le,(hU none).le⟩,fun k => ?_⟩
  rcases lt_trichotomy (a k) 0 with h|h|h
  · have he := hU (some k)
    simp only [hi,if_pos h,lt_div_iff_of_neg h] at he
    linarith
  · simpa [h] using h₁ k
  have he := hL (some k)
  simp only [lo,if_pos h,div_lt_iff₀ h] at he
  linarith

/-- Affine form A*x+B*y+D. -/
structure Form where
  A : ℝ
  B : ℝ
  D : ℝ

def Form.value (f : Form) (z : ℂ) : ℝ := f.A*z.re + (f.B*z.im + f.D)

abbrev Rows (I : Type) := I ⊕ (I × I)

/-- The projected coefficients and constants after eliminating x. -/
def project (F : I → Form) : Rows I → ℝ × ℝ
  | .inl i => ((F i).B,(F i).D+max (F i).A 0)
  | .inr (i,j) =>
    if 0 < (F i).A ∧ (F j).A < 0 then
      ((F i).A*(F j).B-(F j).A*(F i).B,(F i).A*(F j).D-(F j).A*(F i).D)
    else (0,1)

/-- A finite Boolean combination of sign tests. -/
def passes (F : I → Form) : Prop :=
  compatible (fun i => (project F i).1) (fun i => (project F i).2)

theorem eliminate_square (F : I → Form) :
    (∃ z ∈ Q, ∀ i, 0 < (F i).value z) ↔ passes F := by
  unfold passes
  rw [← eliminate_unit]
  constructor
  · rintro ⟨z,hz,h⟩
    have hx := (eliminate_unit (fun i => (F i).A) (fun i => (F i).B*z.im+(F i).D)).mp
      ⟨z.re,hz.1,h⟩
    refine ⟨z.im,hz.2,?_⟩
    rintro (i|⟨i,j⟩)
    · simp only [project]
      linarith only [hx.1 i]
    simp only [project]
    split
    · rename_i ht
      linarith only [hx.2 i j ht.1 ht.2]
    norm_num
  rintro ⟨y,hy,h⟩
  have hc : compatible (fun i => (F i).A) (fun i => (F i).B*y+(F i).D) := by
    constructor
    · intro i
      have hs := h (.inl i)
      simp only [project] at hs
      linarith
    intro i j hi hj
    have hs := h (.inr (i,j))
    simp only [project,if_pos (And.intro hi hj)] at hs
    linarith
  obtain ⟨x,hx,ht⟩ := (eliminate_unit _ _).mpr hc
  exact ⟨⟨x,y⟩,⟨hx,hy⟩,ht⟩

end ACMGI
