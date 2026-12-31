import ACMGI.Private

/-! Limits of labelled configurations. Keep the indices of every block
fixed before taking the subsequence. Only the source inequalities may fail
in the limit. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

lemma boundary_compact : IsCompact boundary := by
  have hc : IsClosed {p : ℂ | p.re = 0 ∨ p.re = 1 ∨ p.im = 0 ∨ p.im = 1} :=
    (isClosed_eq Complex.continuous_re continuous_const).union
      ((isClosed_eq Complex.continuous_re continuous_const).union
      ((isClosed_eq Complex.continuous_im continuous_const).union
       (isClosed_eq Complex.continuous_im continuous_const)))
  exact square_compact.inter_right hc

variable {n : ℕ} {L : Partition n}
variable {ι : Type} [Fintype ι] {F : ι → Light} {a : ℝ}
  {G : ℕ → ι → Light} {b : ℕ → ℝ}

structure Approaches (G : ℕ → ι → Light) (b : ℕ → ℝ) (F : ι → Light) (a : ℝ) : Prop where
  widths : Tendsto b atTop (𝓝 a)
  points : ∀ i, Tendsto (fun k => (G k i).origin) atTop (𝓝 (F i).origin)
  axes : ∀ i, Tendsto (fun k => axis (G k i) (b k)) atTop (𝓝 (axis (F i) a))
  bounds : ∀ k, b k ∈ Icc 0 (2*π)
  covers : ∀ k, Covers (G k) (fun _ => b k)

omit [Fintype ι] in
lemma Approaches.miss (h : Approaches G b F a) {x : ℂ} {i : ι} (hx : x ∉ cap (F i) a) :
    ∀ᶠ k in atTop, x ∉ cap (G k i) (b k) := by
  have hm : x ≠ (F i).origin ∧ a/2 < dist (bearing (F i).origin x) (axis (F i) a) := by
    simpa [cap,not_or] using hx
  have hp := (tendsto_const_nhds (x:=x)).sub (h.points i)
  have ht := (Complex.continuousAt_arg_coe_angle (sub_ne_zero.mpr hm.1)).tendsto.comp hp
  have hd := (h.widths.div_const 2).eventually_lt (ht.dist (h.axes i)) hm.2
  filter_upwards [hd,hp.eventually (eventually_ne_nhds (sub_ne_zero.mpr hm.1))] with k hk hn
  exact fun hc => hk.not_ge (Or.resolve_left hc (sub_ne_zero.mp hn))

lemma Approaches.cover (h : Approaches G b F a) (hu : a ≤ 2*π) : Covers F (fun _ => a) := by
  intro x hx
  by_contra! hn
  have he : ∀ᶠ k in atTop, ∀ i, x ∉ cap (G k i) (b k) :=
    eventually_all.mpr fun i => h.miss (fun hc => hn i (cap_region hu hx hc))
  obtain ⟨k,hk⟩ := he.exists
  obtain ⟨i,hi⟩ := h.covers k x hx
  exact hk i (region_cap (h.bounds k).2 hi)

def Labelled (L : Partition n) (G : Indices L → Light) : Prop :=
  ∀ i j : Indices L, (G i).origin = (G j).origin ↔ i.1 = j.1

theorem limiting_cover (hn : 0 < n) (L : Partition n) :
    ∃ (G : ℕ → Indices L → Light) (b : ℕ → ℝ) (F : Indices L → Light),
    (∀ k, Labelled L (G k)) ∧ Approaches G b F (alphaFor L) := by
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sInf
    (show (feasibleFor L).Nonempty from ⟨_,feasible_right_angle hn L⟩) ⟨0,fun _ h => h.1⟩
  have hex (k) : ∃ H, Labelled L H ∧ Covers H (fun _ => u k) := by
    obtain ⟨_,_,H,⟨e,he⟩,hc⟩ := hs k
    refine ⟨fun i => H (e i),he,fun z hz => ?_⟩
    obtain ⟨i,hi⟩ := hc z hz
    exact ⟨e.symm i,by simpa using hi⟩
  choose H hL hC using hex
  let X := fun k i => ((H k i).origin,(axis (H k i) (u k)).toReal)
  have hcomp : IsCompact {x : Indices L → ℂ × ℝ | ∀ i, x i ∈ boundary ×ˢ Icc (-π) π} :=
    isCompact_pi_infinite fun _ => boundary_compact.prod isCompact_Icc
  obtain ⟨x,hx,φ,hφ,ht⟩ := hcomp.tendsto_subseq (x:=X)
    (fun k i => ⟨(H k i).onBoundary,Ioc_subset_Icc_self (Angle.toReal_mem_Ioc (axis (H k i) (u k)))⟩)
  let F := fun i => aimed (x i).1 (hx i).1 ((x i).2 : Angle) (alphaFor L)
  refine ⟨H ∘ φ,u ∘ φ,F,fun k => hL _,hu.comp hφ.tendsto_atTop,
    fun i => continuous_fst.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht i),?_,fun k => ⟨(hs _).1,(hs _).2.1⟩,fun _ => hC _⟩
  intro i
  have ha := Angle.continuous_coe.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht i))
  simpa only [F,axis_aimed,Function.comp_def,X,Angle.coe_toReal] using ha

end ACMGI
