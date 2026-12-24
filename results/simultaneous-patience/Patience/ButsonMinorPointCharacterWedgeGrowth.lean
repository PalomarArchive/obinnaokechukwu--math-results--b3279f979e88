module
public import Patience.ButsonMinorPointCharacterExplicitPerron
public import Mathlib.NumberTheory.LSeries.SumCoeff

/-! # Ordinary nonprincipal character partial sums

Periodic cancellation is the first input in Montgomery–Vaughan
Lemma 10.15. It is for genuine character coefficients, independent
of any zero-free assertion or completed L-function estimate.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Complex
noncomputable section

private theorem character_range_period_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (∑ n ∈ range q, χ (n:ZMod q))=0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he (n : Fin q) : ZMod.finEquiv q n=((n:ℕ):ZMod q) := by
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv q n)]
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  simp_rw [← he]
  change (∑ x : Fin q, χ ((ZMod.finEquiv q).toEquiv x))=0
  rw [Equiv.sum_comp (ZMod.finEquiv q).toEquiv]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private theorem character_range_period {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (k:ZMod q)‖ ≤ (q:ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n<q
    · calc
        _ ≤ ∑ k ∈ range n,‖χ (k:ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ range n,(1:ℝ) := sum_le_sum (fun k _ => χ.norm_le_one _)
        _ ≤ _ := by simpa using (show (n:ℝ)≤q by exact_mod_cast h.le)
    · have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
      have hqn : q≤n := le_of_not_gt h
      have hrec := ih (n-q) (by omega)
      conv_lhs => rw [← Nat.add_sub_of_le hqn,Finset.sum_range_add]
      rw [character_range_period_zero χ hχ,zero_add]
      have hsame (k : ℕ) : χ ((q+k:ℕ):ZMod q)=χ (k:ZMod q) := by simp
      simpa only [hsame] using hrec

/-- Actual inclusive sum of a nonprincipal Dirichlet character is
uniformly bounded by a constant times its true modulus. -/
theorem smoothCharacterPrefix_norm_le_level {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ (k:ZMod q)‖ ≤ (q:ℝ)+1 := by
  have hprefix : ∑ k ∈ range (n+1), χ (k:ZMod q) =
      χ (0:ZMod q)+∑ k ∈ Icc 1 n, χ (k:ZMod q) := by
    rw [range_eq_Ico,Ico_add_one_right_eq_Icc]
    have he : Ioc 0 n=Icc 1 n := by ext k; simp [Nat.succ_le_iff]
    simpa only [Nat.cast_zero,he] using
      (add_sum_Ioc_eq_sum_Icc (f:=fun k : ℕ => χ (k:ZMod q)) (Nat.zero_le n)).symm
  have hc : ∑ k ∈ Icc 1 n, χ (k:ZMod q) =
    (∑ k ∈ range (n+1), χ (k:ZMod q))-χ (0:ZMod q) := by rw [hprefix]; abel
  rw [hc]
  exact (norm_sub_le _ _).trans (add_le_add (character_range_period χ hχ _) (χ.norm_le_one _))

end
end Patience.Sharp
