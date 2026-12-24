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
public import Patience.ButsonShortIntervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! The spreading step of the short-interval construction. Each original
tap has one signed entry of each colour in every row. The aperiodic
column correlations include both the energy at zero and the upper, genuinely
nonwrapping lag sums. -/

namespace ButsonTowers
namespace ShortIntervalPacket
open scoped BigOperators Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]

def forward (V : ZMod q → Matrix ι ι ℚ) (d : ZMod q) : Matrix ι ι ℚ :=
  ∑ x, if x.val < (x+d).val then (V x).transpose * V (x+d) else 0

omit [DecidableEq ι] in
theorem periodize (V : ZMod q → Matrix ι ι ℚ) (d : ZMod q) (hd : d ≠ 0)
    (hf : ∀ e ≠ 0, forward V e = 0) :
    ∑ x, (V x).transpose * V (x+d) = 0 := by
  let term := fun x : ZMod q => (V x).transpose * V (x+d)
  have rev : (∑ x, if (x+d).val < x.val then term x else 0) =
      (forward V (-d)).transpose := by
    rw [forward, Matrix.transpose_sum]
    apply Fintype.sum_equiv (Equiv.addRight d)
    intro x
    change (if (x+d).val < x.val then term x else 0) =
      (if (x+d).val < (x+d+-d).val then
        (V (x+d)).transpose * V (x+d+-d) else 0).transpose
    simp only [add_neg_cancel_right]
    by_cases lt : (x+d).val < x.val <;> simp [lt,term, Matrix.transpose_mul]
  have split : (∑ x, term x) = forward V d +
      ∑ x, if (x+d).val < x.val then term x else 0 := by
    rw [forward, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have ne : x.val ≠ (x+d).val := by
      intro e
      apply hd
      simpa using ((ZMod.val_injective q) e).symm
    rcases lt_or_gt_of_ne ne with lt | gt
    · simp [lt,lt.not_gt,term]
    · simp [gt,gt.not_gt,term]
  change (∑ x, term x) = 0
  rw [split,rev,hf d hd,hf (-d) (neg_ne_zero.mpr hd)]
  simp

/-- The transpose of the usual block circulant. Its row Gram directly
uses the column correlation of the taps. -/
def cyclicSquare (H : ZMod q → Matrix ι ι ℚ) :
    Matrix (ι × ZMod q) (ι × ZMod q) ℚ :=
  fun i j => H (j.2-i.2) j.1 i.1

theorem cyclic_order [Nonempty ι] (H : ZMod q → Matrix ι ι ℚ)
    (signs : ∀ x, IsSignMatrix (H x))
    (gram : ∀ d, (∑ x, (H x).transpose * H (x+d)) =
      if d = 0 then ((Fintype.card ι * q : ℕ) : ℚ) • 1 else 0) :
    HadamardExists (Fintype.card ι*q) := by
  apply hadamard_exists_of_card (cyclicSquare H)
  · refine ⟨Fintype.card_pos,fun i j => signs _ _ _,?_⟩
    ext ⟨i,u⟩ ⟨j,v⟩
    have h := congrArg (fun M : Matrix ι ι ℚ => M i j) (gram (u-v))
    have changeIndex :
        (∑ x : ZMod q, ∑ k, H (x-u) k i * H (x-v) k j) =
        ∑ x : ZMod q, ∑ k, H x k i * H (x+(u-v)) k j := by
      apply Fintype.sum_equiv (Equiv.subRight u)
      intro x
      simp only [Equiv.subRight_apply]
      have he : x-u+(u-v) = x-v := by abel
      rw [he]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicSquare,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm, changeIndex]
    by_cases huv : u = v
    · subst v
      simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,
        Matrix.one_apply,Prod.ext_iff,ZMod.card] using h
    · simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,
        Matrix.one_apply,Prod.ext_iff,huv,sub_ne_zero.mpr huv,ZMod.card] using h
  · simp [ZMod.card]

def twoColours (T : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) : Prop :=
  ∀ row colour, ∃ a : ι,
    (T row (a,colour)=1 ∨ T row (a,colour)= -1) ∧
    ∀ b, b ≠ a → T row (b,colour)=0

def colourBlock (W : Matrix ι ι ℚ) : Matrix (ι × Fin 2) (ι × Fin 2) ℚ :=
  W.transpose ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)

omit [DecidableEq ι] in
theorem spread_signs (T : Matrix (ι × Fin 2) (ι × Fin 2) ℚ)
    (W : Matrix ι ι ℚ) (ht : twoColours T) (hw : IsSignMatrix W) :
    IsSignMatrix (T*colourBlock W) := by
  intro row ⟨j,c⟩
  obtain ⟨a,ha,hz⟩ := ht row c
  have entry : (T*colourBlock W) row (j,c) = T row (a,c)*W j a := by
    simp only [Matrix.mul_apply,colourBlock,Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply,Matrix.transpose_apply, Matrix.one_apply]
    simp [mul_ite]
    apply Finset.sum_eq_single a
    · intro b _ hb
      rw [hz b hb,zero_mul]
    · simp
  rw [entry]
  rcases ha with h|h <;> rcases hw j a with k|k <;> simp [h,k]

theorem colourBlock_gram (W : Matrix ι ι ℚ) (hw : IsHadamard W) :
    (colourBlock W).transpose * colourBlock W = (Fintype.card ι:ℚ) • 1 := by
  unfold colourBlock
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, hw.2.2,Matrix.smul_kronecker]
  simp

theorem spread [Nonempty ι] (V : ZMod q → Matrix (ι × Fin 2) (ι × Fin 2) ℚ)
    (colours : ∀ t, twoColours (V t)) (W : Matrix ι ι ℚ) (hw : IsHadamard W)
    (energy : ∑ t, (V t).transpose * V t = (2*(q:ℚ)) • 1)
    (lags : ∀ t ≠ 0, forward V t = 0) :
    HadamardExists ((Fintype.card ι*2)*q) := by
  let D := colourBlock W
  let H := fun t => V t * D
  have result := cyclic_order H (fun t => spread_signs _ _ (colours t) hw.2.1)
  simp only [Fintype.card_prod,Fintype.card_fin] at result
  apply result
  intro d
  have transport : (∑ t, (H t).transpose * H (t+d)) =
      D.transpose * (∑ t, (V t).transpose * V (t+d)) * D := by
    simp [H,Matrix.transpose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rw [transport]
  by_cases hd : d = 0
  · subst d
    simp only [add_zero,energy,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,ite_true]
    rw [show D.transpose * D = (Fintype.card ι:ℚ) • 1 from colourBlock_gram W hw,
      smul_smul]
    push_cast
    congr 1
    ring
  · simp [hd,periodize V d hd lags]

/-- A width-2^(w+1), length-q certificate sufficient for spreading.
Only the row colour condition is needed to spread the taps; the paper's
packet definition additionally constrains columns for the recursive operations. -/
structure Certificate (q w : ℕ) [NeZero q] where
  taps : ZMod q → Matrix (Fin (2^w) × Fin 2) (Fin (2^w) × Fin 2) ℚ
  colours : ∀ t, twoColours (taps t)
  energy : ∑ t, (taps t).transpose * taps t = (2*(q:ℚ)) • 1
  lags : ∀ t ≠ 0, forward taps t = 0

theorem Certificate.order {w : ℕ} (s : Certificate q w) :
    HadamardExists (2^(w+1)*q) := by
  obtain ⟨W,hw⟩ := ShortIntervals.walsh w
  simpa [pow_succ] using spread s.taps s.colours W hw s.energy s.lags

theorem interval_from_packets {x : ℝ} (hx : 0 ≤ x) {E : ℕ}
    (packets : ∀ (q : ℕ) [NeZero q], q ≤ ⌊x⌋₊+1 → Odd q →
      ∃ w, w+1 ≤ E ∧ Nonempty (Certificate q w)) :
    ∃ n : ℕ, HadamardExists n ∧ x < n ∧ (n:ℝ) ≤ x+2^E := by
  apply ShortIntervals.short_interval hx
  intro q hb hq
  have : NeZero q := ⟨by obtain ⟨k,hk⟩ := hq; omega⟩
  obtain ⟨w,he,⟨s⟩⟩ := packets q hb hq
  exact ⟨w+1,he,s.order⟩

end ShortIntervalPacket
end ButsonTowers
