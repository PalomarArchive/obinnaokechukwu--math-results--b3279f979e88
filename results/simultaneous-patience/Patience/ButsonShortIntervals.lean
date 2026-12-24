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
public import Patience.ButsonExistence
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact dyadic grid consequences for real Hadamard orders. The odd-part
width bound is an explicit hypothesis of the interval results. -/

namespace ButsonTowers
namespace ShortIntervals

open scoped Kronecker

theorem product_order {m n : ℕ} (hm : HadamardExists m) (hn : HadamardExists n) :
    HadamardExists (m*n) := by
  obtain ⟨A, hA, sA, gA⟩ := hm
  obtain ⟨B, hB, sB, gB⟩ := hn
  apply hadamard_exists_of_card (A ⊗ₖ B)
  · refine ⟨by simpa using Nat.mul_pos hA hB, ?_, ?_⟩
    · intro i j
      change A i.1 j.1 * B i.2 j.2 = 1 ∨ A i.1 j.1 * B i.2 j.2 = -1
      rcases sA i.1 j.1 with h|h <;> rcases sB i.2 j.2 with k|k <;> simp [h,k]
    · change (A ⊗ₖ B) * (A.transpose ⊗ₖ B.transpose) = _
      rw [← Matrix.mul_kronecker_mul, gA, gB, Matrix.smul_kronecker,
        Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
      simp
  · simp

theorem two : HadamardExists 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℚ := fun i j => if i=1 ∧ j=1 then -1 else 1
  refine ⟨H, by decide, ?_, ?_⟩
  · intro i j
    dsimp [H]
    split <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem one : HadamardExists 1 := by
  refine ⟨1,by decide,?_,?_⟩
  · intro i j
    have hij : i=j := Subsingleton.elim _ _
    simp [Matrix.one_apply,hij]
  · simp

theorem dyadic_multiple {n : ℕ} (hn : HadamardExists n) (e : ℕ) :
    HadamardExists (2^e*n) := by
  induction e with
  | zero => simpa using hn
  | succ e ih => simpa [pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      using product_order two ih

theorem walsh (w : ℕ) : HadamardExists (2^w) := by
  simpa using dyadic_multiple one w

/-- Every odd part through the cutoff has some witnessed exponent at most E. -/
def OddWidthThrough (bound E : ℕ) : Prop :=
  ∀ q ≤ bound, Odd q → ∃ e ≤ E, HadamardExists (2^e*q)

theorem whole_grid {bound E m : ℕ} (h : OddWidthThrough bound E)
    (hm : 0 < m) (hb : m ≤ bound) : HadamardExists (2^E*m) := by
  obtain ⟨v,q,hq,heq⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hv : 1 ≤ 2^v := Nat.one_le_two_pow
  have hqb : q ≤ bound := by
    calc q = 1*q := by simp
         _ ≤ 2^v*q := Nat.mul_le_mul_right _ hv
         _ ≤ bound := heq ▸ hb
  obtain ⟨e,he,hw⟩ := h q hqb hq
  have saved := dyadic_multiple hw (E-e+v)
  have eqn : 2^(E-e+v)*(2^e*q) = 2^E*m := by
    rw [heq, ← Nat.mul_assoc, ← pow_add, ← Nat.mul_assoc, ← pow_add]
    congr 2
    omega
  rwa [eqn] at saved

def nextGrid (x E : ℕ) : ℕ := (x/2^E+1)*2^E

theorem nextGrid_bounds (x E : ℕ) :
    x < nextGrid x E ∧ nextGrid x E ≤ x+2^E := by
  have hp : 0 < 2^E := Nat.two_pow_pos _
  have hm := Nat.mod_lt x hp
  have hd := Nat.mod_add_div x (2^E)
  simp only [nextGrid, Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2^E) _]
  omega

theorem nextGrid_order {x E : ℕ} (h : OddWidthThrough (x+1) E) :
    HadamardExists (nextGrid x E) := by
  rw [nextGrid, Nat.mul_comm]
  exact whole_grid h (Nat.succ_pos _) (Nat.succ_le_succ (Nat.div_le_self ..))

theorem short_interval {x : ℝ} (hx : 0 ≤ x) {E : ℕ}
    (h : OddWidthThrough (⌊x⌋₊+1) E) :
    ∃ n : ℕ, HadamardExists n ∧ x < n ∧ (n:ℝ) ≤ x+2^E := by
  let z := ⌊x⌋₊
  obtain ⟨hlo,hhi⟩ := nextGrid_bounds z E
  refine ⟨nextGrid z E,nextGrid_order h,?_,?_⟩
  · exact (Nat.lt_floor_add_one x).trans_le
      (by exact_mod_cast (show z+1 ≤ nextGrid z E by omega))
  · have upper : (nextGrid z E:ℝ) ≤ (z:ℝ)+2^E := by exact_mod_cast hhi
    exact upper.trans (add_le_add_left (Nat.floor_le hx) _)

theorem grid_count (x E len : ℕ) (h : OddWidthThrough (x+len) E) :
    ∃ orders : Finset ℕ, orders.card = len ∧
      ∀ n ∈ orders, x < n ∧ n ≤ x+len*2^E ∧ HadamardExists n := by
  let g : ℕ → ℕ := fun j => nextGrid x E + j * 2^E
  have pos : 0 < 2^E := Nat.two_pow_pos _
  have inj : Function.Injective g := by
    intro i j eq
    apply Nat.eq_of_mul_eq_mul_right pos
    exact Nat.add_left_cancel eq
  refine ⟨(Finset.range len).image g, by simp [Finset.card_image_of_injective _ inj], ?_⟩
  intro n hn
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
  have hjl := Finset.mem_range.mp hj
  obtain ⟨lo,hi⟩ := nextGrid_bounds x E
  have hm := Nat.mul_le_mul_right (2^E) (show j+1 ≤ len by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  refine ⟨by dsimp [g]; omega, by dsimp [g]; omega, ?_⟩
  have eq : g j = 2^E*(x/2^E+1+j) := by
    simp [g, nextGrid, Nat.mul_add, Nat.mul_comm]
  rw [eq]
  apply whole_grid h (Nat.add_pos_left (Nat.succ_pos _) _)
  have := Nat.div_le_self x (2^E)
  omega

/-- The two recurrences in the paper accumulate a single factor 3 per level. -/
theorem width_recurrences (W F : ℕ → ℕ)
    (weak : ∀ i, W (i+1) ≤ 3*W i+2)
    (exactWidth : ∀ i, F (i+1) ≤ 2*W (i+1)+F i+4) (d : ℕ) :
    W d+1 ≤ (W 0+F 0+1)*3^d ∧ F d ≤ 4*((W 0+F 0+1)*3^d) := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    have hpos : 0 < (W 0+F 0+1)*3^d := by positivity
    specialize weak d
    specialize exactWidth d
    rw [pow_succ, ← Nat.mul_assoc]
    omega

end ShortIntervals
end ButsonTowers
