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
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The dyadic digit-matching step uses ordinary integer multiplication.
The factors stay small even though their product lifts the congruence
through successively doubled blocks of bits. -/

namespace ButsonTowers.ShortIntervalDigits

def Admissible (a z : ℕ) : Prop :=
  z = 1 ∨ ∃ j Q : ℕ, a ≤ j ∧ j < 2*a ∧ Odd Q ∧ Q < 2^(2*a-j) ∧ z = 1+2^j*Q

theorem lift_block {a P h : ℕ} (ha : 0 < a) (odd : Odd P)
    (matched : P ≡ h [MOD 2^a]) :
    ∃ z : ℕ, z < 2^(2*a) ∧ Odd z ∧
      P*z ≡ h [MOD 2^(2*a)] ∧ Admissible a z := by
  let M := 2^(2*a)
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let z := ((P : ZMod M)⁻¹*(h : ZMod M)).val
  have cp : P.Coprime 2 := Nat.coprime_two_right.mpr odd
  have full : P*z ≡ h [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, show (z : ZMod M) = _ from
      ZMod.natCast_zmod_val ((P:ZMod M)⁻¹*(h:ZMod M)), ← mul_assoc,
      ZMod.coe_mul_inv_eq_one _ (cp.pow_right _), one_mul]
  have bound : z < M := ZMod.val_lt _
  have low : z ≡ 1 [MOD 2^a] := by
    apply Nat.ModEq.cancel_left_of_coprime ((cp.pow_right a).symm)
    rw [Nat.mul_one]
    exact (full.of_dvd (pow_dvd_pow 2 (by omega : a ≤ 2*a))).trans matched.symm
  have parity := low.of_dvd (show 2 ∣ 2^a by
    simp [Nat.ne_of_gt ha])
  have hz : Odd z := Nat.odd_iff.mpr parity
  refine ⟨z,bound,hz,full,?_⟩
  by_cases one : z=1
  · exact Or.inl one
  have pos : 0 < z := by obtain ⟨k,hk⟩ := hz; omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ z by omega)).mp low.symm
  have htpos : t ≠ 0 := by
    intro et
    simp [et] at ht
    omega
  obtain ⟨i,Q,hQ,hi⟩ := Nat.exists_eq_two_pow_mul_odd htpos
  let j := a+i
  have hzEq : z = 1+2^j*Q := by
    dsimp [j]
    rw [pow_add,Nat.mul_assoc,← hi,← ht]
    omega
  have hpow : 2^j < 2^(2*a) := by
    have hQpos : 1 ≤ Q := by obtain ⟨k,hk⟩ := hQ; omega
    have hp := Nat.mul_le_mul_left (2^j) hQpos
    simp only [Nat.mul_one] at hp
    change z < 2^(2*a) at bound
    omega
  have hj : j < 2*a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hfactor : 2^j*Q < 2^j*2^(2*a-j) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt hj)]
    change z < 2^(2*a) at bound
    omega
  exact Or.inr ⟨j,Q,by dsimp [j]; omega,hj,hQ,Nat.lt_of_mul_lt_mul_left hfactor,hzEq⟩

/-- One multiplication per digit block, including optional factors equal to one. -/
inductive Chain : ℕ → ℕ → Prop
  | start : Chain 0 1
  | step {r P z : ℕ} : Chain r P → Admissible (2^r) z →
      z < 2^(2*2^r) → Chain (r+1) (P*z)

theorem matching_product {h : ℕ} (hh : Odd h) (r : ℕ) :
    ∃ P : ℕ, Chain r P ∧ Odd P ∧ P ≡ h [MOD 2^(2^r)] ∧ P ≤ 2^(2*2^r-2) := by
  induction r with
  | zero =>
    refine ⟨1,.start,by decide,?_,by decide⟩
    simpa [Nat.ModEq,Nat.odd_iff] using (Nat.odd_iff.mp hh).symm
  | succ r ih =>
    obtain ⟨P,chain,odd,matched,bound⟩ := ih
    obtain ⟨z,hz,hodd,hm,ha⟩ := lift_block (Nat.two_pow_pos r) odd matched
    refine ⟨P*z,.step chain ha hz,odd.mul hodd,?_,?_⟩
    · simpa [pow_succ,Nat.mul_comm] using hm
    · calc
        P*z ≤ 2^(2*2^r-2)*2^(2*2^r) := Nat.mul_le_mul bound (Nat.le_of_lt hz)
        _ = 2^(2*2^(r+1)-2) := by
          rw [←pow_add,pow_succ]
          congr 1
          have hp := Nat.two_pow_pos r
          omega

/-- The positive leftover and the exact insertion length after matching. -/
theorem remove_block {h P R : ℕ} (small : P < h) (positive : 0 < R)
    (matched : P ≡ h [MOD 2^R]) :
    ∃ M : ℕ, 0 < M ∧ ∀ e : ℕ, 2*(2^(e+R-1)*M)+2^e*P = 2^e*h := by
  obtain ⟨M,hM⟩ := (Nat.modEq_iff_dvd' small.le).mp matched
  have hEq : h = P+2^R*M := by omega
  refine ⟨M,?_,?_⟩
  · by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hEq
    omega
  · intro e
    have add : e+R=e+R-1+1 := by omega
    have hp : 2*2^(e+R-1) = 2^e*2^R := by
      calc
        2*2^(e+R-1) = 2^(e+R-1+1) := by rw [pow_succ,Nat.mul_comm]
        _ = 2^(e+R) := congrArg (2^·) add.symm
        _ = _ := pow_add _ _ _
    rw [←Nat.mul_assoc,hp,hEq,Nat.mul_add]
    ring

end ButsonTowers.ShortIntervalDigits
