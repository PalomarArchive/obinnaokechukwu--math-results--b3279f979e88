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
public import Patience.ButsonShortIntervalDigits

@[expose] public section

/-! Length and width calculations for the two operations. The assumption
Rules states their preservation of an arbitrary packet predicate. -/

namespace ButsonTowers.ShortIntervalLengths
open ShortIntervalDigits

/-- P w n means that width 2^w attains length n. -/
structure Rules (P : ℕ → ℕ → Prop) : Prop where
  unit : P 1 1
  widen {w W n} : w ≤ W → P w n → P W n
  product {w a b} : P w a → P w b → P w (2*a*b)
  insert {w u a b} : P w a → P u b → P (w+u+1) (2*a+b)

def excess (n : ℕ) : ℕ := n.log2/16-2
def WeakThrough (P : ℕ → ℕ → Prop) (w bits : ℕ) : Prop :=
  ∀ n, 0 < n → n < 2^bits → ∃ e ≤ excess n, P w (2^e*n)

variable {P : ℕ → ℕ → Prop}

theorem length_double (r : Rules P) {w n : ℕ} (hw : 1 ≤ w) (p : P w n)
    (e : ℕ) : P w (2^e*n) := by
  induction e with
  | zero => simpa using p
  | succ e ih =>
    have := r.product (r.widen hw r.unit) ih
    simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using this

theorem raise_excess (r : Rules P) {w e f n : ℕ} (hw : 1 ≤ w)
    (le : e ≤ f) (p : P w (2^e*n)) : P w (2^f*n) := by
  have z := length_double r hw p (f-e)
  rwa [← Nat.mul_assoc,← pow_add,Nat.sub_add_cancel le] at z

/-- Use b and c as the two exterior lengths. Each needs one spare binary shift. -/
theorem pack_three (r : Rules P) {w E i j k a b c : ℕ} (hw : 1 ≤ w)
    (hi : i ≤ E) (hj : j+1 ≤ E) (hk : k+1 ≤ E)
    (ha : P w (2^i*a)) (hb : P w (2^j*b)) (hc : P w (2^k*c)) :
    P (3*w+2) (2^E*(a+b+c)) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ E)
  have pa := raise_excess r hw (by omega : i ≤ e+1) ha
  have pb := raise_excess r hw (by omega : j ≤ e) hb
  have pc := raise_excess r hw (by omega : k ≤ e) hc
  have packet := r.insert pc (r.insert pb pa)
  convert packet using 1
  · omega
  · rw [Nat.add_comm 1 e,pow_succ]
    ring

theorem digit_exact (r : Rules P) {w bits j Q : ℕ} (hw : 1 ≤ w)
    (weak : WeakThrough P w bits) (positive : 0 < Q) (small : Q < 2^j)
    (rangeQ : Q < 2^bits) : P (w+2) (1+2^j*Q) := by
  obtain ⟨e,he,packet⟩ := weak Q positive rangeQ
  have log_lt := (Nat.log2_lt positive.ne').mpr small
  unfold excess at he
  have target := r.insert (raise_excess r hw (by omega : e ≤ j-1) packet) r.unit
  have eq : 2*(2^(j-1)*Q)+1 = 1+2^j*Q := by
    have hpow : 2*2^(j-1) = 2^j := by
      calc
        2*2^(j-1) = 2^(j-1+1) := by rw [pow_succ,Nat.mul_comm]
        _ = _ := congrArg (2^·) (by omega)
    rw [← Nat.mul_assoc,hpow,Nat.add_comm]
  rwa [eq] at target

theorem chain_packet (rules : Rules P) {d n w R : ℕ} (hw : 1 ≤ w)
    (weak : WeakThrough P w (8*R)) (chain : Chain d n) (cap : 2^d ≤ R) :
    P (w+2) (2^d*n) := by
  induction chain with
  | start => simpa using rules.widen (by omega : 1 ≤ w+2) rules.unit
  | @step d n z old factor _ ih =>
    have ds : 2^d ≤ R := by rw [pow_succ] at cap; omega
    have zpacket : P (w+2) z := by
      rcases factor with h | ⟨j,Q,lower,upper,odd,small,hz⟩
      · rw [h]; exact rules.widen (by omega) rules.unit
      · rw [hz]
        have positive : 0 < Q := by obtain ⟨k,hk⟩ := odd; omega
        have ej : 2*2^d-j ≤ j := by omega
        have er : 2*2^d-j ≤ 8*R := by omega
        exact digit_exact rules hw weak positive
          (small.trans_le (Nat.pow_le_pow_right (by decide) ej))
          (small.trans_le (Nat.pow_le_pow_right (by decide) er))
    have newPacket := rules.product (ih ds) zpacket
    simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using newPacket

/-- The intermediate exponent is the number of doubling-of-bits stages.
The bounds on h are precisely the ones used before the final insertion. -/
theorem reduce_excess (rules : Rules P) {w d h : ℕ} (hw : 1 ≤ w) (odd : Odd h)
    (weak : WeakThrough P w (8*2^d)) (room : 2^(2*2^d-2) < h)
    (bits : h < 2^(8*2^d)) : P (2*w+3) (2^d*h) := by
  obtain ⟨n,chain,_,matched,bound⟩ := matching_product odd d
  have center := chain_packet rules hw weak chain (by rfl)
  have small := bound.trans_lt room
  obtain ⟨M,hM,formula⟩ := remove_block small (Nat.two_pow_pos d) matched
  have zeroCase := formula 0
  simp only [Nat.zero_add,pow_zero,one_mul] at zeroCase
  have p1 : 1 ≤ 2^(2^d-1) := Nat.one_le_two_pow
  have mulBound := Nat.mul_le_mul_right M p1
  simp only [one_mul] at mulBound
  have msmall : M < 2^(8*2^d) := by omega
  obtain ⟨e,he,p⟩ := weak M hM msmall
  have log_lt := (Nat.log2_lt hM.ne').mpr msmall
  unfold excess at he
  have level : e ≤ d+2^d-1 := by omega
  have fin := rules.insert (raise_excess rules hw level p) center
  rw [formula d] at fin
  convert fin using 1
  omega

theorem restore_exact (rules : Rules P) {w bW j e M b : ℕ}
    (hw : 1 ≤ w) (smaller : e < j) (outside : P w (2^e*M)) (inside : P bW b) :
    P (w+bW+1) (2^j*M+b) := by
  have joined := rules.insert (raise_excess rules hw (by omega : e ≤ j-1) outside) inside
  have hp : 2*2^(j-1) = 2^j := by
    calc
      2*2^(j-1) = 2^(j-1+1) := by rw [pow_succ,Nat.mul_comm]
      _ = _ := congrArg (2^·) (by omega)
  rwa [← Nat.mul_assoc,hp] at joined

end ButsonTowers.ShortIntervalLengths
