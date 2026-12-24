module
/-
Adapted from Butson Towers, commit 6e57f674312be145bea45dc99ca57f6bf7a66183.
MIT License

Copyright (c) 2020 Sasha Kolpakov
Copyright (c) 2026 OpenAI

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import Patience.ButsonShortIntervalInsertionTap
public import Patience.ButsonShortIntervalInsertionColours

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket
open scoped Kronecker

/-- Each row and each column contains exactly one sign of each colour. -/
def twoSidedColours {ι : Type} (M : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) : Prop :=
  twoColours M ∧ twoColours M.transpose

private theorem neg_colours {ι : Type} (M : Matrix (ι × Fin 2) (ι × Fin 2) ℚ)
    (h : twoColours M) : twoColours (-M) := by
  intro r c
  obtain ⟨j,hj,hz⟩ := h r c
  refine ⟨j,?_,fun k hk => by simp [hz k hk]⟩
  rcases hj with e|e <;> simp [e]

private lemma neg_right_tensor {ι κ : Type} [DecidableEq ι] (M : Matrix κ κ ℚ) :
    -((1 : Matrix ι ι ℚ) ⊗ₖ M)=(1 : Matrix ι ι ℚ) ⊗ₖ (-M) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp

/-- At reflected time indices the same input occupies both opposite
blocks. If it has one sign of each colour in every row and column, so does
the full output at this time index after the XOR reindexing. -/
theorem insertion_opposite_support {n v u : ℕ}
    (E : Fin n → Matrix (Fin (2^v) × Fin 2) (Fin (2^v) × Fin 2) ℚ)
    (W : Fin n → Matrix (Fin (2^u) × Fin 2) (Fin (2^u) × Fin 2) ℚ) (i : Fin n)
    (either : (W i=0 ∧ W i.rev=0 ∧ twoSidedColours (E i) ∧ twoSidedColours (E i.rev)) ∨
        (E i=0 ∧ E i.rev=0 ∧ twoSidedColours (W i) ∧ twoSidedColours (W i.rev))) :
    twoSidedColours ((insertionTap E W i).submatrix (insertionAxis v u) (insertionAxis v u)) := by
  let e := insertionAxis v u
  change twoColours ((insertionTap E W i).submatrix e e) ∧
    twoColours ((insertionTap E W i).transpose.submatrix e e)
  have tr : (insertionTap E W i).transpose = Matrix.fromBlocks
      ((E i).transpose ⊗ₖ (1 : Matrix (Fin (2^u) × Fin 2) (Fin (2^u) × Fin 2) ℚ))
      (-((1 : Matrix (Fin (2^v) × Fin 2) (Fin (2^v) × Fin 2) ℚ) ⊗ₖ W i.rev))
      (1 ⊗ₖ (W i).transpose) (E i.rev ⊗ₖ 1) := by
    rw [insertionTap,Matrix.fromBlocks_transpose]
    congr 1 <;> apply Matrix.ext <;> rintro ⟨a,b⟩ ⟨k,l⟩ <;>
      simp [Matrix.transpose_apply,Matrix.one_apply,eq_comm]
  rw [tr,insertionTap]
  rcases either with ⟨h0,hr,ha,hb⟩|⟨h0,hr,ha,hb⟩
  · simpa [h0,hr,e] using And.intro
      (exterior_colours v u _ _ ha.1 hb.2) (exterior_colours v u _ _ ha.2 hb.1)
  · simpa [h0,hr,neg_right_tensor,e] using And.intro
      (middle_colours v u _ _ ha.1 (neg_colours _ hb.2))
      (middle_colours v u _ _ (neg_colours _ hb.1) ha.2)

end ButsonTowers.ShortIntervalPacket
