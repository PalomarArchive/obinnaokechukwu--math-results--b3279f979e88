module
public import Patience.ButsonMajorPerronCosine
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # Counting all integer candidates in narrow logarithmic phase windows

This is the elementary restricted-height replacement for the long-frequency
prime input in the fixed-polylog regime. We count bad integers, not primes
in short intervals. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Near a multiple of 2π in the logarithmic phase. -/
def perronBadPhase (τ e : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℤ, |τ*log (n:ℝ)-(k:ℝ)*(2*π)|≤e

instance (τ e : ℝ) : DecidablePred (perronBadPhase τ e) := Classical.decPred _

private def perronPhaseWindow (y τ e : ℝ) (k : ℕ) : Finset ℕ :=
  (range (⌊y⌋₊+1)).filter (fun n => 0<n ∧ |τ*log (n:ℝ)-(k:ℝ)*(2*π)|≤e)

/-- Distance in the original integer coordinate is at most y times
distance in the logarithmic coordinate. -/
private theorem natural_sub_le_log_gap {y : ℝ} {m n : ℕ}
    (hm : 0<m) (hmn : m≤n) (hny : (n:ℝ)≤y) :
    (n:ℝ)-(m:ℝ) ≤ y*(log (n:ℝ)-log (m:ℝ)) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hn' : (0:ℝ)<n := by exact_mod_cast hm.trans_le hmn
  have h := log_le_sub_one_of_pos (div_pos hm' hn')
  rw [log_div hm'.ne' hn'.ne'] at h
  have h' : ((n:ℝ)-(m:ℝ))/(n:ℝ) ≤ log (n:ℝ)-log (m:ℝ) := by
    rw [sub_div,div_self hn'.ne']
    linarith
  have hlog : 0≤log (n:ℝ)-log (m:ℝ) :=
    sub_nonneg.mpr (log_le_log hm' (by exact_mod_cast hmn))
  exact ((div_le_iff₀ hn').mp h').trans (by
    rw [mul_comm (log (n:ℝ)-log (m:ℝ))]
    exact mul_le_mul_of_nonneg_right hny hlog)

private theorem perronPhaseWindow_card {y τ e : ℝ}
    (hy : 0≤y) (hτ : 0<τ) (he : 0≤e) (k : ℕ) :
    ((perronPhaseWindow y τ e k).card:ℝ) ≤ 2*e*y/τ+1 := by
  let S := perronPhaseWindow y τ e k
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    let n := S.max' hS
    have hmS : m∈S := S.min'_mem hS
    have hnS : n∈S := S.max'_mem hS
    have hmn : m≤n := S.min'_le n hnS
    have hml := (Finset.mem_filter.mp hmS).2
    have hnl := Finset.mem_filter.mp hnS
    have hny : (n:ℝ)≤y := (Nat.le_floor_iff hy).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hnl.1))
    have hgap : log (n:ℝ)-log (m:ℝ) ≤ 2*e/τ :=
      (le_div_iff₀ hτ).mpr (by linarith [(abs_le.mp hml.2).1,(abs_le.mp hnl.2.2).2])
    have hcard : S.card ≤ n+1-m := by
      have hh : S⊆Icc m n := fun i hi => Finset.mem_Icc.mpr ⟨S.min'_le i hi,S.le_max' i hi⟩
      simpa only [Nat.card_Icc] using Finset.card_le_card hh
    have hc : (S.card:ℝ) ≤ (n:ℝ)+1-(m:ℝ) := by
      have hs : (S.card:ℝ)≤((n+1-m:ℕ):ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hs
      exact hs
    exact hc.trans (by
      have hf := (natural_sub_le_log_gap hml.1 hmn hny).trans
        (mul_le_mul_of_nonneg_left hgap hy)
      linarith only [hf,show y*(2*e/τ)=2*e*y/τ by ring])
  · have h0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card:ℝ)≤_
    rw [h0,Finset.card_empty,Nat.cast_zero]
    positivity

/-- Explicit all-integer bound, uniform even at the lower frequency edge.
The plus-one per phase window charges the possible isolated integers. -/
theorem perronBadIntegers_card {y τ e : ℝ}
    (hy : 1≤y) (hτ : 0<τ) (he : 0≤e) (he₁ : e≤1) :
    (((range (⌊y⌋₊+1)).filter (fun n => 0<n ∧ perronBadPhase τ e n)).card:ℝ) ≤
      (τ*log y+2)*(2*e*y/τ+1) := by
  let L := τ*log y+1
  let K := range (⌊L⌋₊+1)
  let S := (range (⌊y⌋₊+1)).filter (fun n => 0<n ∧ perronBadPhase τ e n)
  have hL : 0≤L := by unfold L; exact add_nonneg (mul_nonneg hτ.le (log_nonneg hy)) zero_le_one
  have hπ : 1≤2*π := by linarith [Real.pi_gt_three]
  have hsub : S ⊆ K.biUnion (perronPhaseWindow y τ e) := by
    intro n hn
    obtain ⟨hnR,hn₀,k,hk⟩ := Finset.mem_filter.mp hn
    have hnR' : (n:ℝ)≤y := (Nat.le_floor_iff (zero_le_one.trans hy)).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hnR))
    have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn₀
    have hn₀' : (0:ℝ)<n := by exact_mod_cast hn₀
    have hln := log_nonneg hn₁
    have hk₀ : 0≤k := by
      by_contra! hneg
      have hk' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
      have hh := mul_le_mul_of_nonneg_right hk' (by positivity : 0≤2*π)
      linarith only [hh,(abs_le.mp hk).2,mul_nonneg hτ.le hln,he₁,Real.pi_gt_three]
    let j := k.toNat
    have hj : (j:ℝ)=(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₀
    have hj₀ : (0:ℝ)≤j := by positivity
    have hjL : (j:ℝ)≤L := by
      have hmul := mul_le_mul_of_nonneg_left (log_le_log hn₀' hnR') hτ.le
      rw [hj]
      have hsmall : (k:ℝ)≤(k:ℝ)*(2*π) := le_mul_of_one_le_right (by exact_mod_cast hk₀) hπ
      unfold L
      linarith only [hmul,hsmall,(abs_le.mp hk).1,he₁]
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hL).mpr hjL)),?_⟩
    refine Finset.mem_filter.mpr ⟨hnR,hn₀,?_⟩
    rwa [hj]
  have hcard : (S.card:ℝ) ≤ ∑ k ∈ K, ((perronPhaseWindow y τ e k).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hK : (K.card:ℝ)≤τ*log y+2 := by
    unfold K
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    have h := Nat.floor_le hL
    unfold L at h
    linarith
  calc
    (S.card:ℝ) ≤ _ := hcard
    _ ≤ ∑ _k ∈ K, (2*e*y/τ+1) := Finset.sum_le_sum (fun k _ => perronPhaseWindow_card (zero_le_one.trans hy) hτ he k)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

end
end Patience.Sharp
