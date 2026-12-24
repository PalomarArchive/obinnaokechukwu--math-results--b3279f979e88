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
public import Patience.ButsonShortIntervalPacket
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! Algebraic identities and tap support used by the product and insertion
operations. The exponent intervals and the identification of each Laurent
coefficient are separate from these identities. -/

namespace ButsonTowers.ShortIntervalPacket

section ProductTap
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product through the intermediate colour chosen by the exponent. -/
def productTap (A B : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) (c : Fin 2) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℚ :=
  fun i j => ∑ k, A i (k,c)*B (k,c) j

omit [DecidableEq ι] in
theorem productTap_colours (A B : Matrix (ι × Fin 2) (ι × Fin 2) ℚ)
    (ha : twoColours A) (hb : twoColours B) (c : Fin 2) :
    twoColours (productTap A B c) := by
  classical
  intro i t
  obtain ⟨a,sa,za⟩ := ha i c
  obtain ⟨b,sb,zb⟩ := hb (a,c) t
  have entry (j : ι × Fin 2) : productTap A B c i j = A i (a,c)*B (a,c) j := by
    apply Finset.sum_eq_single a
    · intro x _ h
      rw [za x h, zero_mul]
    · simp
  refine ⟨b,?_,?_⟩
  · rw [entry]
    rcases sa with h|h <;> rcases sb with k|k <;> simp [h,k]
  · intro j h
    rw [entry,zb j h,mul_zero]

omit [DecidableEq ι] in
theorem productTap_transpose (A B : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) (c : Fin 2) :
    (productTap A B c).transpose = productTap B.transpose A.transpose c := by
  ext i j
  simp [productTap,Matrix.transpose_apply,mul_comm]

end ProductTap

section Matrices
variable {R κ : Type*} [CommRing R] [StarRing R] [Fintype κ] [DecidableEq κ]

theorem delayed_product_gram (A D B : Matrix κ κ R) (a b : R)
    (ha : A.conjTranspose*A=a • 1) (hd : D.conjTranspose*D=1)
    (hb : B.conjTranspose*B=b • 1) :
    (A*D*B).conjTranspose*(A*D*B)=(a*b) • 1 := by
  calc
    _ = (B.conjTranspose*(D.conjTranspose*(A.conjTranspose*A)*D))*B := by
      simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [ha,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hd,
        Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hb,smul_smul]

/-- At a unitary spectral point r is the common reversal phase. The two
operators on separate tensor factors commute across the adjoint. -/
theorem reversed_block_gram (A B : Matrix κ κ R) (r a b : R)
    (hr : star r*r=1) (ha : A.conjTranspose*A=a • 1) (har : A*A.conjTranspose=a • 1)
    (hb : B.conjTranspose*B=b • 1) (hbr : B*B.conjTranspose=b • 1)
    (commute : A.conjTranspose*B=B*A.conjTranspose) :
    let T := Matrix.fromBlocks A B (-(r • B.conjTranspose)) (r • A.conjTranspose)
    T.conjTranspose*T=(a+b) • 1 := by
  have commute' : B.conjTranspose*A=A*B.conjTranspose := by
    simpa using congrArg Matrix.conjTranspose commute
  have hr' : r*star r=1 := by rwa [mul_comm]
  dsimp only
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, neg_mul, mul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ha,har,hb,hbr,commute,commute',← mul_assoc r (star r),hr',one_mul,one_smul,add_neg_cancel]
  rw [← add_smul, ← add_smul, add_comm b a]
  simpa only [Matrix.fromBlocks_smul,smul_zero] using
    congrArg (fun X : Matrix (κ ⊕ κ) (κ ⊕ κ) R => (a+b) • X)
      (Matrix.fromBlocks_one (l:=κ) (m:=κ) (α:=R))

end Matrices
end ButsonTowers.ShortIntervalPacket
