module
public import Patience.ButsonMinorPointFactorSum
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Integer interval counting for Harper's short-progression split

The source short-progression argument factors out a uniquely selected
smooth left factor, fixes one residue for the right factor, and counts
positive integer slots in its remaining interval. This file proves
the exact elementary progression bound, not the sharper smooth
local density estimate. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Any finite subset of a single class of positive modulus in a real
interval of length Z has cardinality at most floor(Z/q)+1. -/
theorem minorProgression_card_le (S : Finset ℕ) {q a : ℕ} (hq : 0<q)
    {B Z : ℝ} (_hZ : 0≤Z)
    (hband : ∀ n∈S, B≤(n:ℝ) ∧ (n:ℝ)≤B+Z)
    (hres : ∀ n∈S, n ≡ a [MOD q]) :
    S.card≤⌊Z/(q:ℝ)⌋₊+1 := by
  classical
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : m∈S := Finset.min'_mem S hS
    have hm_le (n : ℕ) (hn : n∈S) : m≤n := Finset.min'_le S n hn
    let f (n : ℕ) := (n-m)/q
    have hq0 : (0:ℝ)<q := by exact_mod_cast hq
    have hrepr (n : ℕ) (hn : n∈S) : n=m+q*f n := by
      have hmod : m ≡ n [MOD q] := (hres m hm).trans (hres n hn).symm
      have hdiv := (Nat.modEq_iff_dvd' (hm_le n hn)).1 hmod
      change n=m+q*((n-m)/q)
      rw [Nat.mul_comm q, Nat.div_mul_cancel hdiv, Nat.add_sub_of_le (hm_le n hn)]
    have hinj : Set.InjOn f S := by
      intro n hn n' hn' he
      calc
        n = m+q*f n := hrepr n hn
        _ = m+q*f n' := by rw [he]
        _ = n' := (hrepr n' hn').symm
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_range (⌊Z/(q:ℝ)⌋₊+1)]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    apply (le_div_iff₀ hq0).2
    have hnm := hband n hn
    have hmn := hband m hm
    have he : (n:ℝ)=(m:ℝ)+(q:ℝ)*(f n:ℝ) := by exact_mod_cast hrepr n hn
    rw [mul_comm]
    linarith only [hnm.2,hmn.1,he]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty]
    exact Nat.zero_le _

/-- The real version of the elementary interval slot bound. -/
theorem minorProgression_card_le_real (S : Finset ℕ) {q a : ℕ} (hq : 0<q)
    {B Z : ℝ} (hZ : 0≤Z)
    (hband : ∀ n∈S, B≤(n:ℝ) ∧ (n:ℝ)≤B+Z)
    (hres : ∀ n∈S, n ≡ a [MOD q]) :
    (S.card:ℝ)≤Z/(q:ℝ)+1 := by
  have hh : (S.card:ℝ)≤(⌊Z/(q:ℝ)⌋₊:ℝ)+1 := by
    exact_mod_cast minorProgression_card_le S hq hZ hband hres
  exact hh.trans (add_le_add_left (Nat.floor_le (by positivity : 0≤Z/(q:ℝ))) _)

/-- For a fixed invertible left factor m and right residue, taking
products scales the length by m and preserves the one-class bound. -/
theorem minorProgression_card_le_mul (S : Finset ℕ) {q a m : ℕ}
    (hq : 0<q) (hm : 0<m) (hcop : m.Coprime q)
    {B Z : ℝ} (hZ : 0≤Z)
    (hband : ∀ n∈S, B≤((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ)≤B+Z)
    (hres : ∀ n∈S, m*n ≡ a [MOD q]) :
    (S.card:ℝ)≤Z/((m:ℝ)*(q:ℝ))+1 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨n₀,hn₀⟩ := hS
    have hm0 : (0:ℝ)<m := by exact_mod_cast hm
    have hband' (n : ℕ) (hn : n∈S) :
        B/(m:ℝ)≤(n:ℝ) ∧ (n:ℝ)≤B/(m:ℝ)+Z/(m:ℝ) := by
      obtain ⟨hl,hu⟩ := hband n hn
      rw [Nat.cast_mul] at hl hu
      refine ⟨(div_le_iff₀ hm0).2 (by simpa only [mul_comm] using hl),?_⟩
      rw [← add_div]
      exact (le_div_iff₀ hm0).2 (by simpa only [mul_comm] using hu)
    have hres' (n : ℕ) (hn : n∈S) : n ≡ n₀ [MOD q] := by
      have hh := (hres n hn).trans (hres n₀ hn₀).symm
      apply (Nat.modEq_iff_dvd).2
      have h := (Nat.modEq_iff_dvd).1 hh
      push_cast at h
      have he : (m:ℤ)*(n₀:ℤ)-(m:ℤ)*n = (m:ℤ)*((n₀:ℤ)-n) := by ring
      rw [he] at h
      exact hcop.symm.isCoprime.dvd_of_dvd_mul_left h
    simpa only [div_div] using
      minorProgression_card_le_real S hq (div_nonneg hZ hm0.le) hband' hres'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero]
    positivity

end
end Patience.Sharp
