import Iluminacion.Familias

noncomputable section
open Real Set
namespace Luz
variable {n : ℕ}

def puntual (hn : 0 < n) : Particion n where
  r := 1
  m := fun _ => n
  positivas := fun _ => hn
  suma := by simp

theorem producto (hn : 0 < n) : (n : ℝ) * optimo n = π/2 := by
  unfold optimo
  field_simp

theorem extremos (hn : 0 < n) : optimo n ∈ Ioc 0 (π/2) := by
  have hp : 0 < optimo n := by unfold optimo; positivity
  have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨hp, by nlinarith [producto hn]⟩

theorem subdivision (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    ∃ i : Fin n, t ∈ Icc (i.val * optimo n) (i.val * optimo n + optimo n) := by
  classical
  have he : ∃ k : ℕ, t ≤ (k : ℝ) * optimo n + optimo n := by
    refine ⟨n-1, ?_⟩
    rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
    linarith [ht.2, producto hn]
  have hm : Nat.find he < n := by
    have ht' : t ≤ ((n-1 : ℕ) : ℝ) * optimo n + optimo n := by
      rw [Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
      linarith [ht.2, producto hn]
    exact (Nat.find_min' he ht').trans_lt (by omega)
  refine ⟨⟨Nat.find he, hm⟩,?_,Nat.find_spec he⟩
  change (Nat.find he : ℝ) * optimo n ≤ t
  by_cases h : Nat.find he = 0
  · simpa [h] using ht.1
  · have h' := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.find he), Nat.cast_one] at h'
    linarith

def abanico (i : Fin n) : Foco where
  origen := 0
  borde := by simp [frontera,Q]
  inicio := i.val * optimo n
  rango := by
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt i.isLt
    have h := (extremos hn).1
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) h.le,pi_pos],
      by nlinarith [producto hn, pi_pos]⟩

theorem construccion (hn : 0 < n) : optimo n ∈ posiblesDe (puntual hn) := by
  have ha := extremos hn
  refine ⟨ha.1.le, by linarith [ha.2,pi_pos], abanico, ?_, ?_⟩
  · refine ⟨Fintype.equivFinOfCardEq (numero (puntual hn)), fun i j => ?_⟩
    exact ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => rfl⟩
  · intro z hz
    obtain ⟨i,hi⟩ := subdivision hn (cuadrante hz)
    refine ⟨i,hz,Or.inr (Or.inl ?_)⟩
    change (z-0).arg ∈ Icc _ _
    rw [sub_zero]
    exact ⟨hi.1, le_min (Complex.arg_le_pi z) hi.2⟩

theorem minimo_puntual (hn : 0 < n) :
    IsLeast (posiblesDe (puntual hn)) (optimo n) := by
  refine ⟨construccion hn,?_⟩
  rintro a ⟨ha,ha',F,_,hF⟩
  exact cota_uniforme hn ⟨ha,ha',F,hF⟩

theorem minimo_global (hn : 0 < n) : IsLeast (posibles n) (optimo n) := by
  refine ⟨?_,fun _ h => cota_uniforme hn h⟩
  rw [union_familias]
  exact mem_iUnion.mpr ⟨puntual hn,construccion hn⟩

theorem comparacion (hn : 0 < n) (L : Particion n) :
    alfaDe (puntual hn) ≤ alfaDe L := by
  rw [alfaDe, (minimo_puntual hn).csInf_eq]
  exact cota_familia hn L

theorem minimo_particiones (hn : 0 < n) :
    IsLeast (range (alfaDe (n := n))) (alfa n) := by
  have he : alfa n = alfaDe (puntual hn) :=
    (minimo_global hn).csInf_eq.trans (minimo_puntual hn).csInf_eq.symm
  rw [he]
  refine ⟨mem_range_self _, ?_⟩
  rintro _ ⟨L,rfl⟩
  exact comparacion hn L

theorem conjetura (hn : 0 < n) :
    alfa n = π / (2 * (n : ℝ)) ∧
    alfaDe (puntual hn) = π / (2 * (n : ℝ)) ∧
    ∀ L : Particion n, π / (2 * (n : ℝ)) ≤ alfaDe L :=
  ⟨(minimo_global hn).csInf_eq, (minimo_puntual hn).csInf_eq, cota_familia hn⟩

theorem uno : alfa 1 = π/2 := by simpa using (conjetura (n := 1) (by decide)).1
theorem dos : alfa 2 = π/4 := by convert (conjetura (n := 2) (by decide)).1 using 1; norm_num
theorem tres : alfa 3 = π/6 := by convert (conjetura (n := 3) (by decide)).1 using 1; norm_num
theorem cuatro : alfa 4 = π/8 := by convert (conjetura (n := 4) (by decide)).1 using 1; norm_num

end Luz
