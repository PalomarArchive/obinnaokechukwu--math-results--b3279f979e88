module
public import Patience.ProfileSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Fit, positive copy count, spare actions and loss from rounding a rank -/
@[expose] public section
namespace Patience.Profile

theorem pack (N : ℕ) (hn : 2^128≤N) :
    0<copies N ∧ slack N < blockSize N ∧
    copies N*blockSize N+slack N+allowance N=N ∧
    128*(copies N*blockSize N+slack N) ≤ 4^(guard N) ∧
    allowance N ≤ 60*widthLog N := by
  obtain ⟨hd,hg⟩ := large_guard N hn
  obtain ⟨hr,_,_,hu,_⟩ := block_selection N hn
  have hK : 129 ≤ widthLog N := by dsimp [widthLog]; omega
  have hu' : 0<blockSize N := by dsimp [blockSize]; positivity
  have hga : 128 ≤ guard N := by dsimp [guard]; omega
  have hov : 2*allowance N ≤ N := by
    apply le_trans _ hg
    unfold allowance
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hga
    rw [hk]; ring_nf; omega
  have hu2 : 2*blockSize N ≤ N := by
    have hh := Nat.mul_le_mul_left (blockSize N) (by omega : 4≤widthLog N)
    omega
  have hpos : blockSize N ≤ room N := by dsimp [room]; omega
  have hsum : copies N*blockSize N+slack N=room N := by
    simpa only [copies,slack,Nat.mul_comm (room N / blockSize N)] using
      Nat.div_add_mod (room N) (blockSize N)
  have hpow : 128*N ≤ 4^(guard N) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have he : 128*2^(Nat.log 2 N+1)=2^(guard N) := by
      rw [guard,show Nat.log 2 N+8=Nat.log 2 N+1+7 by omega,pow_add]; ring
    exact ((Nat.mul_le_mul_left 128 hh.le).trans_eq he).trans (Nat.pow_le_pow_left (by decide) _)
  refine ⟨Nat.div_pos hpos hu',Nat.mod_lt _ hu',?_,?_,?_⟩
  · rw [hsum,room]; omega
  · rw [hsum]; exact (Nat.mul_le_mul_left 128 (Nat.sub_le _ _)).trans hpow
  · dsimp [allowance,guard,widthLog]; omega

/-- The actual rank k lies below l full blocks, overshooting by less than u.
Only the natural division remainder and the already reserved actions are lost. -/
theorem cover_rank (N k : ℕ) (hn : 2^128≤N) (hk : 0<k) (hfit : k≤copies N*blockSize N) :
    ∃ l, l≤copies N ∧ k≤l*blockSize N ∧
      N-k ≤ (copies N-l)*blockSize N + allowance N + 2*blockSize N := by
  obtain ⟨_,hp,hs,_,_⟩ := pack N hn
  let u := blockSize N
  change k ≤ copies N*u at hfit
  have hu : 0<u := Nat.zero_lt_of_lt hp
  let l := (k-1)/u+1
  have hdiv := Nat.div_add_mod (k-1) u
  have hmod := Nat.mod_lt (k-1) hu
  have hl : l≤copies N := by
    have hh : k-1<copies N*u := by omega
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hu).mpr hh)
  have hmult : l*u=(k-1)/u*u+u := by simp [l,Nat.add_mul]
  have he : (copies N-l)*u+l*u=copies N*u := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hl]
  have hsmall : k≤l*u := by rw [hmult]; rw [Nat.mul_comm u] at hdiv; omega
  have hlarge : l*u<k+u := by rw [hmult]; rw [Nat.mul_comm u] at hdiv; omega
  refine ⟨l,hl,hsmall,?_⟩
  change N-k ≤ (copies N-l)*u+allowance N+2*u
  change slack N<u at hp
  change copies N*u+slack N+allowance N=N at hs
  omega

end Patience.Profile
