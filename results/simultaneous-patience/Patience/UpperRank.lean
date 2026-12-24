module
public import Patience.UpperRetained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rank-dependent part of the vertex bound -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Upper

/-- Centered difference determinant bound D_b in product form. -/
@[expose] public noncomputable def minorBound (q : ℝ) (b : ℕ) : ℝ :=
  Real.sqrt (b+1) * ((q/2) * Real.sqrt (b+1)) ^ b

set_option maxHeartbeats 1600000 in
/-- For k+1 positive actions the retained system has exactly s-(k+1)
unknowns. This gives the finite rank bound for an actual extreme optimum,
not assuming a choice of active or retained minors. -/
public theorem extreme_row_rank_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℤ) (q : ℝ) (hq : 0 ≤ q) (hG : ∀ i j, (G i j : ℝ) ∈ Set.Icc 0 q)
    (x : ι → ℝ) (v : ℝ) (hx : IsMixed x)
    (hg : RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) x v)
    (hmax : ∀ y w, IsMixed y → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) y w → w ≤ v)
    (hext : ∀ u w, IsMixed u → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) u v →
      IsMixed w → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) w v →
      (∀ i, x i = (u i + w i)/2) → u = w)
    (k : ℕ) (hk : k < (positiveSupport x).card) :
    let b := (positiveSupport x).card - (k+1)
    rankCost x (k+1) ≤ ((k+1 : ℕ) : ℝ) * (1 + (b:ℝ)*minorBound q b) := by
  classical
  let P := G.map (fun z : ℤ => (z : ℝ))
  let L := largeActions x (k+1)
  let S := smallActions x (k+1)
  let b := (positiveSupport x).card - (k+1)
  let E := (L.equivFinOfCardEq (card_largeActions x (k+1))).symm
  let e : Fin b ↪ ι := E.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hL (j : Fin b) : e j ∈ L := (E j).property
  have hlarge : range e = (L : Set ι) := by
    ext i; constructor
    · rintro ⟨j,rfl⟩; exact hL j
    · intro h; exact ⟨E.symm ⟨i,h⟩, by change (E (E.symm ⟨i,h⟩)).val = i; simp⟩
  have hU : S ∪ L = positiveSupport x := union_small_large x (k+1)
  have hdis : Disjoint S L := disjoint_small_large x (k+1)
  have hepos (i : Fin b) : 0 < x (e i) := (mem_positiveSupport x _).mp
    (hU ▸ Finset.mem_union_right S (hL i))
  obtain ⟨i₀,hi₀⟩ : S.Nonempty := by
    rw [← Finset.card_pos, show S.card = k+1 from card_smallActions x hk]; omega
  have ho : ∃ i ∉ range e, 0 < x i := ⟨i₀, by rw [hlarge]; exact Finset.disjoint_left.mp hdis hi₀,
    (mem_positiveSupport x i₀).mp (hU ▸ Finset.mem_union_left L hi₀)⟩
  obtain ⟨_,e',he',_⟩ := exists_support_enum x hx
  obtain ⟨f,hf,_⟩ := support_active_system e' P x v he' hx hg hmax hext
  let j₀ := f 0
  let T := {k // (x ᵥ* P) k = v}
  let B : Matrix T (Fin b) ℝ := Matrix.of fun j i => P (e i) j.val - P (e i) j₀
  obtain ⟨g, hdet⟩ := exists_nonsingular_row_minor B
    (tight_difference_injective P x v hx hg hmax hext e hepos ho j₀)
  let rows : Fin (b+1) → κ := Fin.cons j₀ (fun i => (g i).val)
  let C : Matrix (Fin (b+1)) (Fin b) ℤ := Matrix.of fun i j => G (e j) (rows i)
  let F : Matrix (Fin (b+1)) S ℤ := Matrix.of fun i j => G j.val (rows i)
  have hC : (differences C).det ≠ 0 := by
    intro h; apply hdet
    have eq : B.submatrix g id = (differences C).map (fun z : ℤ => (z : ℝ)) := by
      ext i j; simp [B, C, differences, P, rows]
    rw [eq, ← Int.cast_det, h, Int.cast_zero]
  have hsplit (a : ι → ℝ) :
      (∑ i, x i * a i) = (∑ j, x (e j) * a (e j)) + ∑ j : S, x j.val * a j.val := by
    have hfull : (∑ i ∈ positiveSupport x, x i * a i) = ∑ i, x i * a i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi; rw [mem_positiveSupport] at hi
      rw [le_antisymm (le_of_not_gt hi) (hx.1 i), zero_mul]
    have hel : ∑ j, x (e j) * a (e j) = ∑ i ∈ L, x i * a i := by
      exact (E.sum_comp (fun j : L => x j.val * a j.val)).trans (Finset.sum_coe_sort L (fun i => x i * a i))
    rw [← hfull, ← hU, Finset.sum_union hdis, hel, Finset.sum_coe_sort S (fun i => x i * a i)]
    exact add_comm _ _
  have hsys : (differences C).map (fun z : ℤ => (z : ℝ)) *ᵥ (fun j => x (e j)) =
      -(∑ j : S, x j.val • (fun i => ((differences F i j : ℤ) : ℝ))) := by
    ext i
    have hzero : (∑ r, x r * (P r (g i).val - P r j₀)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((g i).property.trans (hf 0).symm)
    rw [hsplit] at hzero
    simp only [Matrix.mulVec, dotProduct, C, F, differences, rows, Pi.smul_apply,
      Pi.neg_apply, Finset.sum_apply, map_apply, of_apply, Fin.cons_zero, Fin.cons_succ,
      Int.cast_sub, smul_eq_mul]
    apply eq_neg_of_add_eq_zero_left
    change (∑ j, (P (e j) (g i).val - P (e j) j₀) * x (e j)) +
      (∑ j : S, x j.val * (P j.val (g i).val - P j.val j₀)) = 0
    convert hzero using 2
    apply Finset.sum_congr rfl
    intro j _; exact mul_comm _ _
  have hd : 0 ≤ minorBound q b := by unfold minorBound; positivity
  apply rankCost_le_of_large_le x hk hx.1 hx.2 hd
  intro i hi
  obtain ⟨j,rfl⟩ : i ∈ range e := hlarge.symm ▸ hi
  have hh := retained_grid_bound q hq C F (fun r s => hG _ _) (fun r s => hG _ _)
    hC (fun j => x (e j)) (fun j : S => x j.val) (fun j => hx.1 _) hsys j
  simpa only [Finset.sum_coe_sort, minorBound] using hh

end Patience.Upper
