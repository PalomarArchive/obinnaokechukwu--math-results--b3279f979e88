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
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]

/-- A tap polynomial and its reversed transpose, with integer exponents. -/
noncomputable def series (V : ZMod q → Matrix ι ι ℚ) : AddMonoidAlgebra (Matrix ι ι ℚ) ℤ :=
  ∑ x, AddMonoidAlgebra.single (x.val : ℤ) (V x)

noncomputable def adjointSeries (V : ZMod q → Matrix ι ι ℚ) : AddMonoidAlgebra (Matrix ι ι ℚ) ℤ :=
  ∑ x, AddMonoidAlgebra.single (-(x.val : ℤ)) (V x).transpose

private theorem gram_coeff (V : ZMod q → Matrix ι ι ℚ) (j : ℤ) :
    (adjointSeries V * series V).coeff j =
      ∑ x, ∑ y, if -(x.val:ℤ)+y.val=j then (V x).transpose*V y else 0 := by
  simp [adjointSeries,series,Finset.sum_mul,Finset.mul_sum,AddMonoidAlgebra.coeff_sum,
    Finsupp.single_apply]
  rw [Finset.sum_comm]; simp only [eq_comm]

theorem coeff_energy (V : ZMod q → Matrix ι ι ℚ) :
    (adjointSeries V * series V).coeff 0 = ∑ x, (V x).transpose * V x := by
  rw [gram_coeff]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ ne
    have unequal : -(x.val:ℤ)+y.val ≠ 0 := by
      intro eq
      exact ne ((ZMod.val_injective q) (by omega))
    rw [ite_eq_right unequal]
  · simp

/-- Coefficients at opposite integer lags are transposes. -/
theorem coeff_neg (V : ZMod q → Matrix ι ι ℚ) (k : ℤ) :
    (adjointSeries V * series V).coeff (-k) = ((adjointSeries V * series V).coeff k).transpose := by
  rw [gram_coeff,gram_coeff,Matrix.transpose_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : -(y.val:ℤ)+x.val= -k
  · rw [ite_eq_left h,ite_eq_left (by omega)]
    simp [Matrix.transpose_mul]
  · rw [ite_eq_right h,ite_eq_right (by omega)]
    simp

theorem coeff_forward (V : ZMod q → Matrix ι ι ℚ) (d : ZMod q) (hd : d≠0) :
    (adjointSeries V * series V).coeff (d.val:ℤ) = forward V d := by
  rw [gram_coeff,forward]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x+d)]
  · have qpos := NeZero.pos q
    have lx := ZMod.val_lt x
    have ld := ZMod.val_lt d
    have pd : 0<d.val := Nat.pos_of_ne_zero (fun z => hd ((ZMod.val_eq_zero d).mp z))
    rw [ZMod.val_add]
    by_cases room : x.val+d.val<q
    · rw [Nat.mod_eq_of_lt room]
      simp [show x.val<x.val+d.val by omega]
    · rw [Nat.mod_eq_sub_mod (by omega : q≤x.val+d.val),
          Nat.mod_eq_of_lt (by omega : x.val+d.val-q<q)]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro y _ ne
    have unequal : -(x.val:ℤ)+y.val ≠ d.val := by
      intro eq
      have natEq : y.val=x.val+d.val := by omega
      apply ne
      simpa using congrArg (fun t : ℕ => (t:ZMod q)) natEq
    rw [ite_eq_right unequal]
  · simp

theorem series_gram_of_lags (V : ZMod q → Matrix ι ι ℚ) (E : Matrix ι ι ℚ)
    (energy : ∑ x, (V x).transpose*V x=E) (lags : ∀ d≠0, forward V d=0) :
    adjointSeries V * series V=AddMonoidAlgebra.single 0 E := by
  have positive (k : ℤ) (hk : 0<k) : (adjointSeries V * series V).coeff k=0 := by
    by_cases inside : k < q
    · let d := (k.toNat : ZMod q)
      have dv : (d.val:ℤ)=k := by
        change (((k.toNat : ZMod q).val:ℕ):ℤ)=k
        rw [ZMod.val_natCast_of_lt (by omega)]
        omega
      have dn : d≠0 := by
        intro z
        simp [z] at dv
        omega
      rw [←dv,coeff_forward V d dn,lags d dn]
    · rw [gram_coeff]
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      have := ZMod.val_lt y
      rw [ite_eq_right (by omega)]
  apply AddMonoidAlgebra.coeff_inj.mp
  apply Finsupp.ext
  intro k
  rcases lt_trichotomy k 0 with neg|rfl|pos
  · have eq := coeff_neg V (-k)
    rw [neg_neg,positive (-k) (by omega)] at eq
    rw [eq,Matrix.transpose_zero,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne neg.ne]
  · simpa [coeff_energy] using energy
  · rw [positive _ pos,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne pos.ne']

/-- A literal Laurent Gram identity supplies every aperiodic correlation
required by a spreading certificate. -/
theorem certificate_of_series_gram {w : ℕ}
    (V : ZMod q → Matrix (Fin (2^w)×Fin 2) (Fin (2^w)×Fin 2) ℚ)
    (col : ∀ t, twoColours (V t))
    (gram : adjointSeries V * series V = AddMonoidAlgebra.single 0 ((2*(q:ℚ)) • 1)) :
    Nonempty (Certificate q w) := by
  refine ⟨⟨V,col,?_,?_⟩⟩
  · rw [← coeff_energy,gram]
    simp
  · intro d ne
    rw [← coeff_forward V d ne,gram]
    have nz : (d.val:ℤ)≠0 := by exact_mod_cast ((ZMod.val_ne_zero d).mpr ne)
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne nz]

end ButsonTowers.ShortIntervalPacket
