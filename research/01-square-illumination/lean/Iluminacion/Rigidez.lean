import Iluminacion.Cuadrado

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace Luz

/-- Distancia del foco al centro dividida por la distancia de un vértice. -/
def factor (f : Foco) : ℝ := √(radio2 (centrar f.origen) / 2)

lemma rango_factor (f : Foco) : factor f ∈ Icc 0 1 := by
  have h := (anillo f.borde).2
  exact ⟨sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩

private theorem proyeccion (p : ℂ) (t : ℝ) : pie p t ^ 2 ≤ radio2 p := by
  unfold pie radio2
  have h := sin_sq_add_cos_sq t
  linarith [congrArg (fun u : ℝ => p.re^2*u) h, congrArg (fun u : ℝ => p.im^2*u) h,
    sq_nonneg (p.re*sin t - p.im*cos t)]

theorem rayo_ponderado (f : Foco) (t : ℝ) :
    rayo (pie (centrar f.origen) t) (parametro (centrar f.origen) t) ≤
      ENNReal.ofReal (factor f) * ENNReal.ofReal π := by
  let p := centrar f.origen
  let c := parametro p t
  let s := pie p t
  have h₁ : 1 ≤ radio2 p := (anillo f.borde).1
  have h₂ : radio2 p ≤ 2 := (anillo f.borde).2
  have h₃ : s^2 ≤ radio2 p := proyeccion p t
  have he : c = 1 - radio2 p + s^2 := rfl
  change rayo s c ≤ _
  rw [momento (show c ≤ s^2 by linarith)]
  by_cases hc : 0 < c
  · have hd : s ≤ factor f * √(1+c) := by
      have hf : factor f ^ 2 = radio2 p / 2 := Real.sq_sqrt (by linarith)
      have hg : s^2 ≤ (factor f * √(1+c))^2 := by
        rw [mul_pow, hf, Real.sq_sqrt (by positivity), he]
        nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]
      nlinarith [mul_nonneg (rango_factor f).1 (sqrt_nonneg (1+c))]
    rw [← cuerda hc, ← mul_assoc, ← ENNReal.ofReal_mul (rango_factor f).1]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hd) (zero_le _)
  · have hz : ∀ x : ℝ, peso (c-x^2) = 0 := fun x => peso_cero (by nlinarith)
    simp [hz]

theorem suma_ponderada {ι : Type} [Fintype ι] {F : ι → Foco} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : Cubre F a) : π/2 ≤ ∑ i, factor (F i) * a i := by
  have hp (i) := mul_nonneg (rango_factor (F i)).1 (ha i)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => hp i))).mp
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal π)
    (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top).mp
  refine (masa_cubierta hc).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_mul (rango_factor (F i)).1, ← mul_assoc, mul_comm (ENNReal.ofReal π)]
  exact cota_integrada (F i).rango.2 (rayo_ponderado (F i))

def Vertice (p : ℂ) : Prop :=
  (p.re = 0 ∨ p.re = 1) ∧ (p.im = 0 ∨ p.im = 1)

theorem factor_uno (f : Foco) (h : factor f = 1) : Vertice f.origen := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := f.borde.1
  have hu := (anillo f.borde).1
  have he : factor f ^ 2 = radio2 (centrar f.origen) / 2 := Real.sq_sqrt (by linarith)
  rw [h] at he
  simp only [radio2,centrar] at he
  have a := mul_nonneg hx (sub_nonneg.mpr hx')
  have b := mul_nonneg hy (sub_nonneg.mpr hy')
  constructor
  · by_contra! hn
    nlinarith [mul_pos (lt_of_le_of_ne hx (Ne.symm hn.1)) (sub_pos.mpr (lt_of_le_of_ne hx' hn.2))]
  · by_contra! hn
    nlinarith [mul_pos (lt_of_le_of_ne hy (Ne.symm hn.1)) (sub_pos.mpr (lt_of_le_of_ne hy' hn.2))]

theorem solo_vertices {ι : Type} [Fintype ι] {F : ι → Foco} {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hc : Cubre F a) (he : ∑ i, a i = π/2) (i : ι) :
    Vertice (F i).origen := by
  apply factor_uno
  apply le_antisymm (rango_factor (F i)).2
  by_contra! hi
  have hlt : ∑ j, factor (F j) * a j < ∑ j, a j := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_of_le_one_left (ha j).le (rango_factor (F j)).2
    · exact ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_left (ha i) hi⟩
  exact (suma_ponderada (fun j => (ha j).le) hc).not_gt (he ▸ hlt)

end Luz
