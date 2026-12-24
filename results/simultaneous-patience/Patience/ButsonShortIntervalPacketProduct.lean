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
public import Patience.ButsonShortIntervalPacketOperations
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket

/-- Times 2bi+bδ+j in the delayed product run through the entire output
interval once, including times at both boundaries. -/
def productIndex (a b : ℕ) : (Fin a × Fin 2) × Fin b ≃ Fin (2*a*b) :=
  ((Equiv.prodCongr finProdFinEquiv (.refl _)).trans finProdFinEquiv).trans
    (finCongr (by rw [Nat.mul_comm a 2]))

theorem productIndex_val {a b : ℕ} (i : Fin a) (c : Fin 2) (j : Fin b) :
    ((productIndex a b ((i,c),j)):ℕ)=2*b*i.val+b*c.val+j.val := by
  change j.val+b*(c.val+2*i.val)=_
  ring

section Evaluation
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {a b : ℕ}

def colourProjection (c : Fin 2) : Matrix (ι×Fin 2) (ι×Fin 2) R :=
  Matrix.diagonal (fun j => if j.2=c then 1 else 0)

def eval (A : Fin a → Matrix ι ι R) (z : R) : Matrix ι ι R :=
  ∑ i, z^i.val • A i

def productCoefficients (A : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) R)
    (B : Fin b → Matrix (ι×Fin 2) (ι×Fin 2) R) (k : Fin (2*a*b)) :=
  let x := (productIndex a b).symm k
  A x.1.1 * colourProjection x.1.2 * B x.2

theorem productCoefficients_at (A : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) R)
    (B : Fin b → Matrix (ι×Fin 2) (ι×Fin 2) R) (i : Fin a) (c : Fin 2) (j : Fin b) :
    productCoefficients A B (productIndex a b ((i,c),j))=A i*colourProjection c*B j := by
  simp [productCoefficients]

theorem rational_projected_tap (A B : Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (c : Fin 2) :
    A*colourProjection c*B=productTap A B c := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [colourProjection,Matrix.mul_diagonal,Fintype.sum_prod_type]
  fin_cases c <;> simp [productTap]

theorem eval_product (A : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) R)
    (B : Fin b → Matrix (ι×Fin 2) (ι×Fin 2) R) (z : R) :
    eval (productCoefficients A B) z =
      eval A (z^(2*b)) * (∑ c : Fin 2, z^(b*c.val) • colourProjection c) * eval B z := by
  unfold eval
  have split := (productIndex a b).sum_comp
    (fun k : Fin (2*a*b) => z^k.val • productCoefficients A B k)
  rw [←split,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,productIndex_val,
    productCoefficients_at,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_mul,←pow_add]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,c]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Nat.add_comm]

end Evaluation
end ButsonTowers.ShortIntervalPacket
