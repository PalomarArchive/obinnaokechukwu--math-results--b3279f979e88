module
public import Patience.PrimitivePrimes
public import Patience.PrimitiveLoss
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Charging the second modular loss to its immediately preceding prefix -/

namespace Patience.Primitive
open Matrix Module

/-- Column prefix of a stream. The values at positions ≥r play no role. -/
@[expose] public def headMatrix {h : ℕ} {k : Type} (X : ℕ → Fin h → k) (r : ℕ) : Matrix (Fin h) (Fin r) k :=
  Matrix.of fun i j => X j.val i

/-- A loss at step r+1 (zero-based index r): the fresh column lies in the old span. -/
@[expose] public def loses {h : ℕ} {k : Type} [Field k] (X : ℕ → Fin h → k) (r : ℕ) : Prop :=
  X r ∈ (headMatrix X r).mulVecLin.range

public theorem prefix_rank_step {h : ℕ} {k : Type} [Field k] (X : ℕ → Fin h → k) (r : ℕ)
    [Decidable (loses X r)] :
    (headMatrix X (r+1)).rank = (headMatrix X r).rank + if loses X r then 0 else 1 := by
  have he : (headMatrix X (r+1)).col = Fin.snoc (α:=fun _ => Fin h → k) (headMatrix X r).col (X r) := by
    funext j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast j => rw [Fin.snoc_castSucc]; rfl
  rw [← Matrix.finrank_span_range_col,he,Fin.range_snoc,← Matrix.finrank_span_range_col (headMatrix X r)]
  by_cases ht : loses X r
  · rw [ite_eq_left ht,add_zero]
    change X r ∈ (headMatrix X r).mulVecLin.range at ht
    rw [Matrix.range_mulVecLin] at ht
    rw [Submodule.span_insert_eq_span ht]
  · rw [ite_eq_right ht,Submodule.span_insert,sup_comm]
    apply Submodule.finrank_sup_span_singleton
    change X r ∉ (headMatrix X r).mulVecLin.range at ht
    rwa [Matrix.range_mulVecLin] at ht

/-- On a failure at h+1 there is a genuine loss *after* an already deficient headMatrix.
No future event is included in the conditional probability of that next column. -/
public theorem exists_second_loss {h : ℕ} {k : Type} [Field k] (X : ℕ → Fin h → k)
    (hbad : (headMatrix X (h+1)).rank < h) :
    ∃ r : Fin (h+1), (headMatrix X r.val).rank < r.val ∧ loses X r.val := by
  classical
  by_contra! hh
  have HI : ∀ r ≤ h+1, r ≤ (headMatrix X r).rank+1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have ha := ih (by omega)
      have hb := prefix_rank_step X r
      by_cases hl : loses X r
      · rw [ite_eq_left hl,add_zero] at hb
        have hn : ¬ (headMatrix X r).rank < r := fun H => (hh ⟨r,by omega⟩ H) hl
        omega
      · rw [ite_eq_right hl] at hb; omega
  have := HI (h+1) le_rfl
  omega

/-- The first h columns being nonsingular is used only in this deterministic
containment. Evaluation of the candidate list itself sees exactly the r old columns. -/
public theorem bad_prime_has_charged_loss {h p : ℕ} [Fact p.Prime]
    (X : ℕ → Fin h → ℤ) (hfirst : (headMatrix X h).det ≠ 0)
    (hbad : (headMatrix (fun n i => (X n i : ZMod p)) (h+1)).rank < h) :
    ∃ r : Fin (h+1), p ∈ prefixPrimes (headMatrix X r.val)ᵀ ∧
      (headMatrix (fun n i => (X n i : ZMod p)) r.val).rank < r.val ∧
      (headMatrix (fun n i => (X n i : ZMod p)) r.val).rank < h ∧ loses (fun n i => (X n i : ZMod p)) r.val := by
  obtain ⟨r,hr,hl⟩ := exists_second_loss _ hbad
  have hrh : r.val ≤ h := by omega
  refine ⟨r,?_,hr,by omega,hl⟩
  apply rank_loss_prime_mem
  · let A := (headMatrix X h).map (Int.castRingHom ℝ)
    have hdet : A.det ≠ 0 := by
      rw [show A.det = (Int.castRingHom ℝ) (headMatrix X h).det from ((Int.castRingHom ℝ).map_det _).symm]
      change (((headMatrix X h).det : ℤ):ℝ) ≠ 0
      exact_mod_cast hfirst
    have hlin := (Matrix.linearIndependent_cols_of_det_ne_zero hdet).comp (Fin.castLE hrh) (Fin.castLE_injective _)
    let B := ((headMatrix X r.val)ᵀ).map (Int.castRingHom ℝ)
    have hi : LinearIndependent ℝ B.row := hlin
    simpa only [Fintype.card_fin] using hi.rank_matrix
  · let M := headMatrix (fun n i => (X n i : ZMod p)) r.val
    change Mᵀ.rank < r.val
    rwa [Matrix.rank_transpose]

end Patience.Primitive
