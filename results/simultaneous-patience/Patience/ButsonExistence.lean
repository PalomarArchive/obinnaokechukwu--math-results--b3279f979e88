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
public import Patience.ButsonScalarFrame

@[expose] public section

namespace ButsonTowers

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

def HadamardExists (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℚ, IsHadamard H

theorem hadamard_reindex (H : Matrix ι ι ℚ) (e : κ ≃ ι)
    (h : IsHadamard H) : IsHadamard (H.submatrix e e) := by
  refine ⟨?_,?_,?_⟩
  · rw [Fintype.card_congr e]
    exact h.1
  · intro i j
    exact h.2.1 (e i) (e j)
  · have ht : (H.submatrix e e).transpose = H.transpose.submatrix e e := rfl
    rw [ht,Matrix.submatrix_mul_equiv,h.2.2]
    ext i j
    simp [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply,
      Fintype.card_congr e]

theorem hadamard_exists_of_card {n : ℕ} (H : Matrix ι ι ℚ)
    (h : IsHadamard H) (hcard : Fintype.card ι = n) : HadamardExists n := by
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨H.submatrix e e,hadamard_reindex H e h⟩

end ButsonTowers
