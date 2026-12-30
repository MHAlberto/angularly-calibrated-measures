import Iluminacion.Cuadrado

noncomputable section
open Real Set
namespace Luz

/-- Las partes se enumeran para etiquetar los orígenes. El orden es libre. -/
structure Particion (n : ℕ) where
  r : ℕ
  m : Fin r → ℕ
  positivas : ∀ i, 0 < m i
  suma : ∑ i, m i = n

variable {n : ℕ}

abbrev Indices (L : Particion n) := (j : Fin L.r) × Fin (L.m j)

def Familia (L : Particion n) (F : Fin n → Foco) : Prop :=
  ∃ e : Indices L ≃ Fin n, ∀ i j : Indices L,
    (F (e i)).origen = (F (e j)).origen ↔ i.1 = j.1

theorem numero (L : Particion n) : Fintype.card (Indices L) = n := by
  simp [Indices, Fintype.card_sigma, L.suma]

theorem clasificacion (F : Fin n → Foco) : ∃ L : Particion n, Familia L F := by
  classical
  let p := fun i => (F i).origen
  let e := Fintype.equivFin (range p)
  let g := e ∘ rangeFactorization p
  have onto : Function.Surjective g := e.surjective.comp rangeFactorization_surjective
  let T := fun j => {i // g i = j}
  let m := fun j => Fintype.card (T j)
  have pos : ∀ j, 0 < m j := by
    intro j
    obtain ⟨i,hi⟩ := onto j
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  have total : ∑ j, m j = n := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
    rw [Fintype.card_sigma, Fintype.card_fin] at h
    exact h
  let L : Particion n := ⟨_,m,pos,total⟩
  let b : Indices L ≃ Fin n :=
    (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin (T j)).symm)).trans
      (Equiv.sigmaFiberEquiv g)
  have hb (i : Indices L) : g (b i) = i.1 := ((Fintype.equivFin (T i.1)).symm i.2).property
  refine ⟨L,b,fun i j => ?_⟩
  rw [← hb i, ← hb j]
  change p (b i) = p (b j) ↔ e _ = e _
  rw [e.injective.eq_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def posibles (n : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ a ≤ 2*π ∧ ∃ F : Fin n → Foco, Cubre F (fun _ => a)}

def posiblesDe (L : Particion n) : Set ℝ :=
  {a | 0 ≤ a ∧ a ≤ 2*π ∧ ∃ F : Fin n → Foco, Familia L F ∧ Cubre F (fun _ => a)}

def alfa (n : ℕ) := sInf (posibles n)
def alfaDe (L : Particion n) := sInf (posiblesDe L)
def optimo (n : ℕ) : ℝ := π / (2 * (n : ℝ))

theorem union_familias (n : ℕ) : posibles n = ⋃ L : Particion n, posiblesDe L := by
  apply Set.ext
  intro a
  rw [mem_iUnion]
  constructor
  · rintro ⟨h,h',F,hF⟩
    obtain ⟨L,hL⟩ := clasificacion F
    exact ⟨L,h,h',F,hL,hF⟩
  · rintro ⟨L,h,h',F,_,hF⟩
    exact ⟨h,h',F,hF⟩

theorem cota_uniforme (hn : 0 < n) {a : ℝ} (ha : a ∈ posibles n) : optimo n ≤ a := by
  obtain ⟨ha,_,F,hF⟩ := ha
  have h := suma_angular (fun _ => ha) hF
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold optimo
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem cuadrante {z : ℂ} (hz : z ∈ Q) : z.arg ∈ Icc 0 (π/2) :=
  ⟨Complex.arg_nonneg_iff.mpr hz.2.1, Complex.arg_le_pi_div_two_iff.mpr (.inl hz.1.1)⟩

/-- Coloca un origen en 0 y los demás a distancias distintas sobre la base. -/
def base {r : ℕ} (i : Fin r) : Foco where
  origen := ⟨(i.val : ℝ) / r,0⟩
  borde := by
    have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    refine ⟨⟨⟨by dsimp; positivity, ?_⟩,le_rfl, zero_le_one⟩, .inr (.inr (.inl rfl))⟩
    dsimp
    rw [div_le_iff₀ hr, one_mul]
    exact_mod_cast i.isLt.le
  inicio := 0
  rango := ⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩

theorem realizable (hn : 0 < n) (L : Particion n) : π/2 ∈ posiblesDe L := by
  let e : Indices L ≃ Fin n := Fintype.equivFinOfCardEq (numero L)
  let F := fun i => base (e.symm i).1
  have hr : 0 < L.r := (Nat.zero_le _).trans_lt (e.symm ⟨0,hn⟩).1.isLt
  refine ⟨by positivity, by linarith [pi_pos], F, ⟨e,?_⟩,?_⟩
  · intro i j
    simp only [F, e.symm_apply_apply]
    constructor
    · intro h
      have hh := congrArg Complex.re h
      change (i.1.val : ℝ) / L.r = (j.1.val : ℝ) / L.r at hh
      have hh' := (div_left_inj' (by positivity : (L.r : ℝ) ≠ 0)).mp hh
      exact Fin.ext (by exact_mod_cast hh')
    · intro h
      rw [h]
  · intro z hz
    let i : Indices L := ⟨⟨0,hr⟩,⟨0,L.positivas _⟩⟩
    refine ⟨e i,hz,Or.inr ?_⟩
    have h0 : (F (e i)).origen = 0 := by
      simp only [F,e.symm_apply_apply]
      apply Complex.ext <;> simp [base,i]
    rw [h0, sub_zero]
    left
    change z.arg ∈ Icc 0 (min π (0+π/2))
    rw [zero_add, min_eq_right (by linarith [pi_pos])]
    exact cuadrante hz

theorem cota_familia (hn : 0 < n) (L : Particion n) : optimo n ≤ alfaDe L := by
  apply le_csInf ⟨_,realizable hn L⟩
  rintro a ⟨ha,ha',F,_,hF⟩
  exact cota_uniforme hn ⟨ha,ha',F,hF⟩

theorem intervalo_familia (hn : 0 < n) (L : Particion n) :
    alfaDe L ∈ Icc (optimo n) (π/2) := by
  exact ⟨cota_familia hn L, csInf_le ⟨0,fun _ h => h.1⟩ (realizable hn L)⟩

end Luz

