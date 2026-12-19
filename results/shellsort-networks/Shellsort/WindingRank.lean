module

public import Shellsort.Inversions
public import Mathlib.Data.Prod.Lex
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-! # Rank witnesses for the first expanded gap (Lemma 4)
The auxiliary phase lives on the actual additive circle. The second score
component decreases with the position, making comparisons on a plateau exact.
-/

namespace Shellsort

variable {q : ℝ} {n : ℕ}

/-- Movement of size m in the position index sends a circle point U to U+m·a. -/
noncomputable def windingScore (a U : AddCircle q) (i : Fin n) : ℝ ×ₗ ℤ :=
  toLex ((i.val : ℝ) - ‖U + i.val • a‖, -(i.val : ℤ))

theorem windingScore_injective (a U : AddCircle q) : Function.Injective (windingScore (n:=n) a U) := by
  intro i j he
  have h := congrArg (fun x : ℝ ×ₗ ℤ => (ofLex x).2) he
  change -(i.val : ℤ) = -(j.val : ℤ) at h
  exact Fin.ext (by omega)

/-- A ranked permutation realizes all comparisons of the signed circle perturbation. -/
theorem exists_winding_rank (a U : AddCircle q) :
    ∃ A : Equiv.Perm (Fin n), ∀ i j, A i < A j ↔ windingScore a U i < windingScore a U j :=
  exists_ranking _ (windingScore_injective a U)

/-- If an earlier displacement is strictly contracted, every comparison at that gap
has strictly increasing primary score. -/
theorem windingScore_lt_of_contracted (a U : AddCircle q) {b : ℕ}
    (hb : ‖b • a‖ < b) {i j : Fin n} (hj : j.val = i.val + b) :
    windingScore a U i < windingScore a U j := by
  rw [windingScore, windingScore, Prod.Lex.toLex_lt_toLex]
  left
  change (i.val : ℝ)-‖U+i.val • a‖ < (j.val : ℝ)-‖U+j.val • a‖
  rw [hj, Nat.cast_add, add_nsmul, ← add_assoc]
  linarith [norm_add_le (U+i.val • a) (b • a)]

/-- Exact equivalence at a pair: a weak threshold crossing is a strict rank inversion. -/
theorem windingScore_inversion_iff (a U : AddCircle q) {i j : Fin n} (hij : i < j) :
    windingScore a U j < windingScore a U i ↔
      (j.val:ℝ) - i.val ≤ ‖U+j.val • a‖-‖U+i.val • a‖ := by
  rw [windingScore, windingScore, Prod.Lex.toLex_lt_toLex]
  change ((j.val:ℝ)-‖U+j.val • a‖ < (i.val:ℝ)-‖U+i.val • a‖ ∨
    (j.val:ℝ)-‖U+j.val • a‖ = (i.val:ℝ)-‖U+i.val • a‖ ∧ -(j.val:ℤ) < -(i.val:ℤ)) ↔ _
  have hi : i.val < j.val := hij
  have hz : -(j.val:ℤ) < -(i.val:ℤ) := by exact_mod_cast neg_lt_neg (show (i.val:ℤ) < j.val by exact_mod_cast hi)
  simp only [hz, and_true, ← le_iff_lt_or_eq]
  constructor <;> intro H <;> linarith

/-- The same ranked permutation meets the full ordered prefix and realizes every
weak crossing at once; the witness can change with the phase U. -/
theorem exists_admissible_winding (a U : AddCircle q) (prior : List ℕ)
    (hcontract : ∀ b ∈ prior, ‖b • a‖ < b) :
    ∃ A : Equiv.Perm (Fin n), (∀ b ∈ prior, GapOrdered b A) ∧
      ∀ i j : Fin n, i < j → (A j < A i ↔
        (j.val:ℝ)-i.val ≤ ‖U+j.val • a‖-‖U+i.val • a‖) := by
  obtain ⟨A,hA⟩ := exists_winding_rank (n:=n) a U
  refine ⟨A, ?_, fun i j hij => (hA j i).trans (windingScore_inversion_iff a U hij)⟩
  intro b hmem i j hval
  exact ((hA i j).2 (windingScore_lt_of_contracted a U (hcontract b hmem) hval)).le

end Shellsort
