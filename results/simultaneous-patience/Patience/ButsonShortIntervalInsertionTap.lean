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
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket
open scoped Kronecker
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {n : ℕ}

/-- The middle window runs forward at upper right and backwards at lower left.
The exterior windows occupy the two diagonal blocks. -/
def insertionTap (E : Fin n → Matrix ι ι ℚ) (W : Fin n → Matrix κ κ ℚ) (v : Fin n) :
    Matrix ((ι×κ) ⊕ (ι×κ)) ((ι×κ) ⊕ (ι×κ)) ℚ :=
  Matrix.fromBlocks (E v ⊗ₖ 1) (1 ⊗ₖ W v) (-(1 ⊗ₖ (W v.rev).transpose)) ((E v.rev).transpose ⊗ₖ 1)

end ButsonTowers.ShortIntervalPacket
