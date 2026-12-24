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
public import Patience.ButsonShortIntervalPacketCorrelations
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Poly (ι : Type*) [Fintype ι] [DecidableEq ι] := AddMonoidAlgebra (Matrix ι ι ℚ) ℤ
abbrev ScalarPoly := AddMonoidAlgebra ℚ ℤ

/-- Read each entry of a matrix-valued Laurent polynomial as a scalar Laurent polynomial. -/
def laurentEntries (p : Poly ι) : Matrix ι ι ScalarPoly :=
  fun i j => AddMonoidAlgebra.ofCoeff (p.coeff.mapRange (fun A => A i j) rfl)

theorem laurentEntries_coeff (p : Poly ι) (i j : ι) (k : ℤ) :
    (laurentEntries p i j).coeff k=p.coeff k i j := rfl

theorem entries_add (p q : Poly ι) : laurentEntries (p+q)=laurentEntries p+laurentEntries q := by
  ext i j k
  simp [laurentEntries_coeff,Matrix.add_apply]

theorem entries_zero : laurentEntries (0 : Poly ι)=0 := by
  ext i j k
  simp [laurentEntries_coeff]

private theorem entries_single (k : ℤ) (A : Matrix ι ι ℚ) (i j : ι) :
    laurentEntries (AddMonoidAlgebra.single k A) i j=AddMonoidAlgebra.single k (A i j) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext t
  rw [laurentEntries_coeff]
  by_cases eq : k=t <;> simp [eq]

theorem entries_mul (p q : Poly ι) : laurentEntries (p*q)=laurentEntries p*laurentEntries q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [entries_zero]
  | add x y hx hy => simp [add_mul,entries_add,hx,hy]
  | single k A =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp [entries_zero]
    | add x y hx hy => simp [mul_add,entries_add,hx,hy]
    | single t B =>
      apply Matrix.ext
      intro i j
      rw [AddMonoidAlgebra.single_mul_single,entries_single]
      simp only [Matrix.mul_apply,entries_single,AddMonoidAlgebra.single_mul_single]
      change AddMonoidAlgebra.single (k+t) (∑ z, A i z*B z j) = _
      exact map_sum (AddMonoidAlgebra.singleAddHom (R:=ℚ) (M:=ℤ) (k+t)) _ _

theorem entries_one : laurentEntries (1 : Poly ι)=1 := by
  ext i j
  rw [AddMonoidAlgebra.one_def,entries_single]
  by_cases h : i=j <;> simp [Matrix.one_apply,h,AddMonoidAlgebra.one_def]

def laurentEntriesHom : Poly ι →+* Matrix ι ι ScalarPoly where
  toFun := laurentEntries
  map_zero' := entries_zero
  map_one' := entries_one
  map_mul' := entries_mul
  map_add' := entries_add

theorem laurentEntries_injective : Function.Injective (laurentEntriesHom (ι:=ι)) := by
  intro p q h
  apply AddMonoidAlgebra.coeff_inj.mp
  ext k i j
  exact congrArg (fun M : Matrix ι ι ScalarPoly => (M i j).coeff k) h

def laurentScalar (s : ℚ) : Poly ι := AddMonoidAlgebra.single 0 (s • 1)

theorem laurentScalar_mul (s t : ℚ) :
    (laurentScalar s : Poly ι)*laurentScalar t=laurentScalar (s*t) := by
  simp [laurentScalar,AddMonoidAlgebra.single_mul_single,smul_smul,mul_comm]

theorem laurentScalar_one : (laurentScalar 1 : Poly ι)=1 := by
  simp [laurentScalar,AddMonoidAlgebra.one_def]

theorem laurentScalar_commute (s : ℚ) (p : Poly ι) : laurentScalar s*p=p*laurentScalar s := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]
  | single k A => simp [laurentScalar,AddMonoidAlgebra.single_mul_single]

/-- Square Laurent matrices over rational coefficients also have their right Gram
when their left Gram is a nonzero rational scalar. -/
theorem reverse_laurent_gram {A B : Poly ι} {s : ℚ} (hs : s≠0) (gram : A*B=laurentScalar s) :
    B*A=laurentScalar s := by
  let _ : IsDedekindFiniteMonoid (Poly ι) :=
    IsDedekindFiniteMonoid.of_injective laurentEntriesHom laurentEntries_injective
  have u : (laurentScalar s⁻¹*A)*B=1 := by
    rw [mul_assoc,gram,laurentScalar_mul,inv_mul_cancel₀ hs,laurentScalar_one]
  have v := mul_eq_one_comm.mp u
  rw [←mul_assoc,←laurentScalar_commute, mul_assoc] at v
  have eq := congrArg (fun z => laurentScalar s*z) v
  simpa only [←mul_assoc,laurentScalar_mul,mul_inv_cancel₀ hs,laurentScalar_one,
    one_mul,mul_one] using eq

end
end ButsonTowers.ShortIntervalPacket
