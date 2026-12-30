import Iluminacion.Optimo

noncomputable section
open Real Set
namespace Luz

variable {k : ℕ}

def doble (hk : 0 < k) : Particion (2*k) where
  r := 2
  m := fun _ => k
  positivas := fun _ => hk
  suma := by simp

def polo (j : Fin 2) : ℂ := if j = 0 then ⟨1,0⟩ else ⟨0,1⟩
def inicial (j : Fin 2) : ℝ := if j = 0 then π/2 else -(π/2)

private lemma limite_arg {v : ℂ} {b : ℝ} (hv : v ≠ 0) (h : v.arg - b < π)
    (hc : v.im * cos b ≤ v.re * sin b) : v.arg ≤ b := by
  by_contra! ht
  have hp := mul_pos (norm_pos_iff.mpr hv) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht) h)
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg] at hp
  linarith

theorem triangulos {z : ℂ} (hz : z ∈ Q) :
    ∃ j, z = polo j ∨ (z - polo j).arg ∈ Icc (inicial j) (inicial j + π/4) := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hz
  rcases le_total 1 (z.re + z.im) with h|h
  · refine ⟨0,?_⟩
    by_cases he : z = polo 0
    · exact Or.inl he
    have hv := sub_ne_zero.mpr he
    have hr : (z - polo 0).re = z.re - 1 := by simp [polo]
    have hi : (z - polo 0).im = z.im := by simp [polo]
    right
    change (z - polo 0).arg ∈ Icc (π/2) (π/2+π/4)
    constructor
    · apply le_of_not_gt
      rw [Complex.arg_lt_pi_div_two_iff]
      simp only [not_or]
      exact ⟨by linarith, by linarith,hv⟩
    · apply limite_arg hv
      · linarith [Complex.arg_le_pi (z - polo 0), pi_pos]
      · rw [show π/2+π/4 = π-π/4 by ring, cos_pi_sub, sin_pi_sub,
          cos_pi_div_four, sin_pi_div_four, hr, hi]
        nlinarith [mul_nonneg (show 0 ≤ z.re + z.im - 1 by linarith) (Real.sqrt_nonneg 2)]
  · refine ⟨1,?_⟩
    by_cases he : z = polo 1
    · exact Or.inl he
    have hv := sub_ne_zero.mpr he
    have hr : (z - polo 1).re = z.re := by simp [polo]
    have hi : (z - polo 1).im = z.im - 1 := by simp [polo]
    right
    change (z - polo 1).arg ∈ Icc (-(π/2)) (-(π/2)+π/4)
    constructor
    · exact Complex.neg_pi_div_two_le_arg_iff.mpr (.inl (by linarith))
    · apply limite_arg hv
      · have hu := Complex.arg_le_pi_div_two_iff.mpr (Or.inl (show 0 ≤ (z-polo 1).re by linarith))
        linarith [pi_pos]
      · rw [show -(π/2)+π/4 = -(π/4) by ring, cos_neg, sin_neg,
          cos_pi_div_four, sin_pi_div_four, hr, hi]
        nlinarith [mul_nonneg (show 0 ≤ 1 - (z.re + z.im) by linarith) (Real.sqrt_nonneg 2)]

lemma mitad (hk : 0 < k) : optimo (2*k) = optimo k / 2 := by
  unfold optimo
  push_cast
  field_simp


def parFoco (hk : 0 < k) (j : Fin 2) (i : Fin k) : Foco where
  origen := polo j
  borde := by unfold polo; split <;> simp [Q, frontera]
  inicio := inicial j + i.val * optimo (2*k)
  rango := by
    have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
    have hp := (extremos hk).1
    have hu := mul_lt_mul_of_pos_right hi hp
    rw [producto hk] at hu
    have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hp.le
    rw [mitad hk]
    unfold inicial
    split <;> constructor <;> linarith [pi_pos]

theorem cubre_par (hk : 0 < k) {z : ℂ} (hz : z ∈ Q) :
    ∃ j i, z ∈ region (parFoco hk j i) (optimo (2*k)) := by
  obtain ⟨j,hj|hj⟩ := triangulos hz
  · exact ⟨j,⟨0,hk⟩,hz,Or.inl hj⟩
  · let t := (z-polo j).arg
    obtain ⟨i,hi⟩ := subdivision hk (t := 2*(t - inicial j))
      ⟨by unfold t; linarith [hj.1], by unfold t; linarith [hj.2]⟩
    refine ⟨j,i,hz,Or.inr (Or.inl ?_)⟩
    change t ∈ Icc (inicial j + i.val * optimo (2*k)) (min π
      (inicial j + i.val * optimo (2*k) + optimo (2*k)))
    rw [mitad hk]
    exact ⟨by linarith [hi.1], le_min (Complex.arg_le_pi _) (by linarith [hi.2])⟩

theorem optimo_doble (hk : 0 < k) : alfaDe (doble hk) = optimo (2*k) := by
  have hn : 0 < 2*k := by omega
  let e : Indices (doble hk) ≃ Fin (2*k) := Fintype.equivFinOfCardEq (numero _)
  let F := fun i => parFoco hk (e.symm i).1 (e.symm i).2
  have hf : Familia (doble hk) F := by
    refine ⟨e,fun i j => ?_⟩
    simp only [F,e.symm_apply_apply]
    change polo i.1 = polo j.1 ↔ i.1 = j.1
    have inj : Function.Injective polo := by
      intro x y he
      have hr := congrArg Complex.re he
      unfold polo at hr
      split_ifs at hr <;> first | contradiction | omega | norm_num at hr
    exact inj.eq_iff
  have ha := extremos hn
  refine le_antisymm (csInf_le (s := posiblesDe (doble hk)) ⟨0, fun _ h => h.1⟩ ?_)
    (cota_familia hn _)
  refine ⟨ha.1.le,by linarith [ha.2, pi_pos],F,hf,?_⟩
  intro z hz
  obtain ⟨j,i,h⟩ := cubre_par hk hz
  obtain ⟨x,hx⟩ := e.symm.surjective ⟨j,i⟩
  refine ⟨x,?_⟩
  unfold F
  rw [hx]
  exact h

end Luz


