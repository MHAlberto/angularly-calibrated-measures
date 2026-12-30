import Iluminacion.Sector

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace Luz

def Q : Set ℂ := {z | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc 0 1}
def frontera : Set ℂ :=
  {z | z ∈ Q ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1)}

structure Foco where
  origen : ℂ
  borde : origen ∈ frontera
  inicio : ℝ
  rango : inicio ∈ Ioc (-π) π

def region (f : Foco) (a : ℝ) : Set ℂ :=
  {z | z ∈ Q ∧ (z = f.origen ∨ (z-f.origen).arg ∈ arco f.inicio a)}

def Cubre {ι : Type} (F : ι → Foco) (a : ι → ℝ) : Prop :=
  ∀ z ∈ Q, ∃ i, z ∈ region (F i) (a i)

def centrar (p : ℂ) : ℂ := ⟨2*p.re-1,2*p.im-1⟩
def volver (z : ℂ) : ℂ := ⟨(z.re+1)/2,(z.im+1)/2⟩

theorem anillo {p : ℂ} (hp : p ∈ frontera) : radio2 (centrar p) ∈ Icc 1 2 := by
  obtain ⟨⟨⟨hx,hx'⟩,hy,hy'⟩,h⟩ := hp
  have h₁ : (2*p.re-1)^2 ≤ 1 := by nlinarith
  have h₂ : (2*p.im-1)^2 ≤ 1 := by nlinarith
  change 1 ≤ (2*p.re-1)^2 + (2*p.im-1)^2 ∧ (2*p.re-1)^2 + (2*p.im-1)^2 ≤ 2
  refine ⟨?_, by linarith⟩
  rcases h with h|h|h|h <;> rw [h] <;> nlinarith [sq_nonneg (2*p.re-1), sq_nonneg (2*p.im-1)]

theorem disco_en_Q {z : ℂ} (h : radio2 z < 1) : volver z ∈ Q := by
  unfold radio2 at h
  simp only [Q, volver, mem_setOf_eq, mem_Icc]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem diferencia (z p : ℂ) :
    z - centrar p = (↑(2 : ℝ) : ℂ) * (volver z - p) := by
  apply Complex.ext <;> simp [centrar, volver] <;> ring

theorem traslado {z : ℂ} (hz : radio2 z < 1) {f : Foco} {a : ℝ}
    (h : volver z ∈ region f a) : parte (centrar f.origen) f.inicio a z = densidad z := by
  apply indicator_of_mem
  change (z - centrar f.origen).arg ∈ arco f.inicio a
  have he := diferencia z f.origen
  rcases h.2 with h | h
  · rw [h, sub_self, mul_zero] at he
    have hu := (anillo f.borde).1
    rw [← sub_eq_zero.mp he] at hu
    linarith
  · rw [he, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 2)]
    exact h

theorem masa_cubierta {ι : Type} [Fintype ι] {F : ι → Foco} {a : ι → ℝ}
    (hc : Cubre F a) :
    ENNReal.ofReal π * ENNReal.ofReal (π/2) ≤
      ∑ i, ∫⁻ z, parte (centrar (F i).origen) (F i).inicio (a i) z := by
  let g := fun i => parte (centrar (F i).origen) (F i).inicio (a i)
  have hm : ∀ i, Measurable (g i) := fun _ => parte_medible _ _ _
  have hd : ∀ z, densidad z ≤ ∑ i, g i z := by
    intro z
    by_cases hz : radio2 z < 1
    · obtain ⟨i,hi⟩ := hc (volver z) (disco_en_Q hz)
      calc
        _ = g i z := (traslado hz hi).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => g j z) (fun j _ => zero_le _) (Finset.mem_univ i)
    · unfold densidad
      rw [peso_cero (sub_nonpos.mpr (le_of_not_gt hz))]
      exact zero_le _
  refine masa_total.trans ((lintegral_mono hd).trans ?_)
  rw [lintegral_finset_sum Finset.univ (fun i _ => hm i)]

/-- Cota sin hipótesis de igualdad de las aperturas. -/
theorem suma_angular {ι : Type} [Fintype ι] {F : ι → Foco} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : Cubre F a) : π/2 ≤ ∑ i, a i := by
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  apply (ENNReal.ofReal_le_ofReal_iff hs).mp
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal π)
    (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top).mp
  refine (masa_cubierta hc).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := anillo (F i).borde
  exact cota_sector hi.1 hi.2 (F i).rango.2

end Luz


