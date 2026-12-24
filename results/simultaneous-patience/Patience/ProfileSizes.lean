module
public import Patience.ProfileCore
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-! # Explicit dyadic packing for the all-rank profile
Reserve the conversion cost first, then fit repeated blocks with identity padding.
A power of two just below the square root of N / (1+log₂N) suffices. -/
@[expose] public section
namespace Patience.Profile

def widthLog (N : ℕ) := Nat.log 2 N+1
def guard (N : ℕ) := Nat.log 2 N+8
def blockSide (N : ℕ) := 2^Nat.log 2 (Nat.sqrt (N/widthLog N))
def blockSize (N : ℕ) := blockSide N*(blockSide N+1)
def allowance (N : ℕ) := 8*(6*guard N+1)+1
def room (N : ℕ) := N-allowance N
def copies (N : ℕ) := room N / blockSize N
def slack (N : ℕ) := room N % blockSize N

theorem pow_dominates (d : ℕ) (hd : 128 ≤ d) : (d+8)^4 ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    have h : (0:ℤ) ≤ 2*(128+(k:ℤ)+8)^4 -(128+k+1+8)^4 := by ring_nf; positivity
    have hz : (128+k+1+8)^4 ≤ 2*(128+k+8)^4 := by exact_mod_cast sub_nonneg.mp h
    simpa only [Nat.mul_comm _ 2] using hz

theorem large_guard (N : ℕ) (hn : 2^128 ≤ N) :
    128 ≤ Nat.log 2 N ∧ (guard N)^4 ≤ N := by
  have hpos : 0<N := lt_of_lt_of_le (by decide : 0<2^128) hn
  have hd : 128 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hn
  exact ⟨hd,(pow_dominates _ hd).trans (Nat.pow_log_le_self 2 hpos.ne')⟩

theorem block_selection (N : ℕ) (hn : 2^128 ≤ N) :
    let r := blockSide N
    let K := widthLog N
    4 ≤ r ∧ Orders.Available r ∧ K≤r ∧ blockSize N*K≤2*N ∧ N≤5*r^2*K := by
  dsimp only
  obtain ⟨hd,hN⟩ := large_guard N hn
  let K := widthLog N
  let R := Nat.sqrt (N/K)
  let r := blockSide N
  have hK : 129 ≤ K := by dsimp [K,widthLog]; omega
  have hKp : 0<K := by omega
  have hKN : K^4 ≤ N := by
    exact (Nat.pow_le_pow_left (by dsimp [K,widthLog,guard]; omega : K≤guard N) 4).trans hN
  have hRpos : 0<R := by
    apply Nat.sqrt_pos.mpr
    apply Nat.div_pos _ hKp
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) K).trans hKN
  obtain ⟨hav,hrR,hRr⟩ := dyadic_order R hRpos
  change r≤R at hrR; change R<2*r at hRr
  have hrp : 0<r := Nat.pow_pos (by decide : 0<2)
  have hs : R^2≤N/K := Nat.sqrt_le' _
  have hsr : N/K<(R+1)^2 := Nat.lt_succ_sqrt' _
  have hf : N<K*(R+1)^2 := by
    have hh := (Nat.div_lt_iff_lt_mul hKp).mp hsr
    simpa [Nat.mul_comm] using hh
  have hbound : N≤5*r^2*K := by
    have hp := Nat.pow_le_pow_left (by omega : R+1 ≤ 2*r) 2
    have hh := Nat.mul_le_mul_left K hp
    nlinarith [Nat.zero_le (r^2*K)]
  have hrK : K≤r := by
    by_contra! hbad
    have hp := Nat.pow_le_pow_left hbad.le 2
    have hb := Nat.mul_le_mul_right (5*K) hp
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hK
    have hh : K^4>5*K^3 := by rw [hk]; ring_nf; omega
    nlinarith
  refine ⟨by omega,hav,hrK,?_,hbound⟩
  change r*(r+1)*K≤2*N
  have h1 := Nat.pow_le_pow_left hrR 2
  have h2 := (Nat.le_div_iff_mul_le hKp).mp (h1.trans hs)
  have h3 := Nat.mul_le_mul_right K (show r*(r+1)≤2*r^2 by nlinarith [Nat.le_self_pow (by decide : 2≠0) r])
  nlinarith

end Patience.Profile
