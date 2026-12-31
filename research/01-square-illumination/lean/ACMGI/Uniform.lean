import ACMGI.Combinatorial
import Mathlib.Data.Finset.Sort

/-! Non-effective existence of one finite catalogue per size. This argument
uses finiteness of the labelled partition type and real choice. It is
independent of the article's explicit bounded polynomial construction.
In particular this existence proof alone is not an evaluation algorithm. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ACMGI

open scoped Classical
variable {n : ℕ}

lemma blocks_le (L : Partition n) : L.r ≤ n := by
  have h : (∑ _ : Fin L.r, (1:ℕ)) ≤ ∑ i, L.m i :=
    Finset.sum_le_sum fun i _ => L.positive i
  simpa [L.sum_eq] using h

lemma weight_le (L : Partition n) (i : Fin L.r) : L.m i ≤ n :=
  (Finset.single_le_sum (f:=L.m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq L.sum_eq

private def encode (L : Partition n) : Fin (n+1) × (Fin n → Fin (n+1)) :=
  (⟨L.r,Nat.lt_succ_of_le (blocks_le L)⟩,fun i =>
    if h : i.val < L.r then ⟨L.m ⟨i,h⟩,Nat.lt_succ_of_le (weight_le L _)⟩ else 0)

theorem finite_partitions (n : ℕ) : Finite (Partition n) := by
  apply Finite.of_injective encode
  rintro ⟨r,m,hm,hs⟩ ⟨s,k,hk,ht⟩ h
  have he : r = s := congrArg (fun a => a.1.val) h
  subst s
  have hr : r ≤ n := blocks_le (⟨r,m,hm,hs⟩ : Partition n)
  have hm' : m = k := by
    funext i
    have hi := congrArg (fun a => (a.2 (Fin.castLE hr i)).val) h
    simpa [encode,i.isLt] using hi
  subst k
  rfl

lemma common_samples (n : ℕ) (c : ℝ) :
    ∃ A : Alphabet, ∀ L : Partition n, A.CompleteAt L c := by
  letI := finite_partitions n
  let W := {L : Partition n // c ∈ scores L}
  have hs (w : W) := w.property.2
  choose p u hp hi hu hc using hs
  let X := (w : W) × Fin w.val.r
  let Y := (w : W) × Indices w.val
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype Y := Fintype.ofFinite _
  let P := Finset.univ.image fun x : X => p x.1 x.2
  let U := Finset.univ.image fun y : Y => u y.1 y.2
  have hP (z) (hz : z ∈ P) : z ∈ boundary := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact hp _ _
  have hU (z) (hz : z ∈ U) : radiusSq z = 1 := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    exact hu _ _
  refine ⟨⟨P,U,hP,hU⟩,fun L h => ?_⟩
  let w : W := ⟨L,h⟩
  refine ⟨p w,u w,fun i => ?_,hi w,fun j => ?_,hc w⟩
  · exact Finset.mem_image.mpr ⟨⟨w,i⟩,Finset.mem_univ _,rfl⟩
  exact Finset.mem_image.mpr ⟨⟨w,j⟩,Finset.mem_univ _,rfl⟩

theorem catalogue_exists (hn : 0 < n) : ∃ D : Catalogue, D.Valid n := by
  letI := finite_partitions n
  letI : Fintype (Partition n) := Fintype.ofFinite _
  let R : Finset ℝ := insert 0 (insert 1 (Finset.univ.image (fun L : Partition n => threshold L)))
  have hz : 0 ∈ R := by simp [R]
  have ho : 1 ∈ R := by simp [R]
  have hb (x) (hx : x ∈ R) : x ∈ Icc (0:ℝ) 1 := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨le_rfl,zero_le_one⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,b,_⟩ := universal_partition hn L
    exact ⟨a.le,b.le⟩
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨0,hz⟩
  let K := R.card-1
  let e := R.orderEmbOfFin rfl
  let q := fun i => if h : i < R.card then e ⟨i,h⟩ else (0:ℝ)
  have hk : K < R.card := Nat.sub_lt hpos (by decide)
  have hf : q 0 = 0 := by
    dsimp only [q,e]
    rw [dif_pos hpos,Finset.orderEmbOfFin_zero rfl hpos]
    exact le_antisymm (Finset.min'_le _ _ hz) (hb _ (Finset.min'_mem _ _)).1
  have hl : q K = 1 := by
    dsimp only [q,e]
    rw [dif_pos hk,Finset.orderEmbOfFin_last rfl hpos]
    exact le_antisymm (hb _ (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ ho)
  have hq (i) (hi : i ≤ K) : q i ∈ Icc 0 1 := by
    unfold q
    rw [dif_pos (hi.trans_lt hk)]
    exact hb _ (R.orderEmbOfFin_mem rfl _)
  have hs (i) (hi : i < K) : q i < q (i+1) := by
    unfold q
    rw [dif_pos (hi.trans hk),dif_pos (show i+1 < R.card by omega)]
    exact e.strictMono (by simp [Fin.lt_def])
  choose A hA using common_samples n
  let D : Catalogue := ⟨K,q,hf,hl,hs,hq,fun i => A ((q i+q (i+1))/2)⟩
  refine ⟨D,?_,fun L i _ => hA _ L⟩
  intro L i hi x hx y hy
  change i < K at hi
  change x ∈ Ioo (q i) (q (i+1)) at hx
  change y ∈ Ioo (q i) (q (i+1)) at hy
  have hm : threshold L ∈ Set.range e := by
    rw [show Set.range e = (R:Set ℝ) from R.range_orderEmbOfFin rfl]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨L,Finset.mem_univ _,rfl⟩))
  obtain ⟨j,hj⟩ := hm
  have h0 := (hq i hi.le).1
  have ht := (universal_partition hn L).2.2.2.2
  have sep : threshold L ≤ q i ∨ q (i+1) ≤ threshold L := by
    unfold q
    rw [dif_pos (hi.trans hk),dif_pos (show i+1 < R.card by omega),← hj]
    rcases le_or_gt j.val i with h|h
    · exact .inl (e.monotone h)
    exact .inr (e.monotone (show i+1 ≤ j.val from h))
  rw [ht x (h0.trans hx.1.le) (by rcases sep with h|h <;> linarith [hx.1,hx.2]),
    ht y (h0.trans hy.1.le) (by rcases sep with h|h <;> linarith [hy.1,hy.2])]
  rcases sep with h|h
  · exact iff_of_false (not_lt.mpr (h.trans hx.1.le)) (not_lt.mpr (h.trans hy.1.le))
  exact iff_of_true (hx.2.trans_le h) (hy.2.trans_le h)

theorem uniform_multiplicity_formula (hn : 0 < n) :
    ∃ D : Catalogue, D.Valid n ∧ ∀ L : Partition n, alphaFor L = 2 * arccos (D.sumFor L) := by
  obtain ⟨D,hd⟩ := catalogue_exists hn
  exact ⟨D,hd,D.multiplicity_formula hn hd⟩

end ACMGI
