module
public import Patience.ButsonLocalReduction

/-! # The zero fiber in the source's prime-power reduction

The source's geometric sum telescopes one digit at a time: among the
p lifts of zero, one is zero and each of the other p−1 lifts has the
lower-level valuation. This file proves the corresponding exact weights. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

theorem localExponent_zero {p : ℕ} (hp : p.Prime) (m : ℕ) :
    localExponent p m (0 : ZMod (p^m)) = m := by
  simp [localExponent, Nat.Prime.factorization_pow hp]

private theorem localExponent_step_ne_zero {p : ℕ} (hp : p.Prime) (m : ℕ)
    (u : Fin (p^1)) (hu : u.val≠0) :
    localExponent p (m+1) (localLift p m 1 0 u) = m := by
  have hu' : u.val < p := by simpa using u.isLt
  have hnot : ¬ p ∣ u.val := fun hd => hu (Nat.eq_zero_of_dvd_of_lt hd hu')
  have hg : Nat.gcd u.val p = 1 :=
    (hp.coprime_iff_not_dvd.mpr hnot).symm
  have he : Nat.gcd (localLift p m 1 0 u).val (p^(m+1)) = p^m := by
    rw [localLift_val hp, ZMod.val_zero, zero_add]
    conv_lhs => arg 2; rw [pow_succ]
    rw [Nat.gcd_mul_left,hg,mul_one]
  simp [localExponent, he, Nat.Prime.factorization_pow hp]

private theorem localLift_zero_digit {p m : ℕ} (u : Fin (p^1)) (hu : u.val=0) :
    localLift p m 1 0 u = 0 := by simp [localLift, hu]

private theorem sum_step_cases {p : ℕ} (f : Fin (p^1) → ℝ) (A B : ℝ) (hp : 0<p)
    (hf : ∀ u, f u = if u.val=0 then A else B) :
    (∑ u, f u) = A+((p-1:ℕ):ℝ)*B := by
  simp_rw [hf]
  have hr : 0<p^1 := pow_pos hp 1
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hsum : ∀ (k : ℕ),
      (∑ u : Fin (k+1), if u.val=0 then A else B)=A+(k:ℝ)*B := by
    intro k
    rw [Fin.sum_univ_succ]
    simp
  have hs := hsum n
  have he : (p-1:ℕ)=n := by simpa using congrArg (fun q : ℕ => q-1) hn
  rw [he, ← hs]
  exact (finCongr hn).sum_comp (fun u : Fin (n+1) => if u.val=0 then A else B)

private theorem localSmoothWeight_zero_small {p : ℕ} (hp : p.Prime) (m : ℕ)
    {α y : ℝ} (hy : (p:ℝ)≤y) :
    localSmoothWeight p m α y 0 = (p:ℝ)^(-α*(m:ℝ)) := by
  simp [localSmoothWeight,localExponent_zero hp, not_lt_of_ge hy]

private theorem localSmoothWeight_zero_large {p : ℕ} (hp : p.Prime) (m : ℕ)
    {α y : ℝ} (hy : y<(p:ℝ)) :
    localSmoothWeight p m α y 0 = if m=0 then 1 else 0 := by
  simp only [localSmoothWeight,localExponent_zero hp,ite_eq_left hy]
  split_ifs with h
  · simp [h]
  · rfl

/-- Geometric cancellation for the p immediate lifts of the zero residue;
valid also when the lower modulus is one. -/
theorem localPushforward_step_zero {p : ℕ} (hp : p.Prime) (m : ℕ) (α y : ℝ) :
    (∑ u : Fin (p^1), localSmoothWeight p (m+1) α y (localLift p m 1 0 u)) =
      localSmoothWeight p m α y 0 := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  have hmcast : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hφ : (Nat.totient (p^(m+1)):ℝ)=(p:ℝ)^m*((p:ℝ)-1) := by
    rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,hmcast]
  by_cases hy : y<(p:ℝ)
  · rw [localSmoothWeight_zero_large hp m hy]
    refine (sum_step_cases _ 0 (if m=0 then (Nat.totient (p^(m+1)):ℝ)⁻¹ else 0) hp.pos ?_).trans ?_
    · intro u
      by_cases hu : u.val=0
      · rw [ite_eq_left hu,localLift_zero_digit u hu,localSmoothWeight_zero_large hp (m+1) hy]
        simp
      · rw [ite_eq_right hu]
        simp [localSmoothWeight,localExponent_step_ne_zero hp m u hu,hy]
    · by_cases hm : m=0
      · rw [ite_eq_left hm,zero_add,hφ,hm, pow_zero,one_mul,hmcast]
        exact mul_inv_cancel₀ (sub_pos.mpr hp1).ne'
      · simp [hm]
  · have hpy := le_of_not_gt hy
    rw [localSmoothWeight_zero_small hp m hpy]
    let A := (p:ℝ)^(-α*((m+1:ℕ):ℝ))
    let B := (Nat.totient (p^(m+1)):ℝ)⁻¹*(p:ℝ)^((1-α)*(m:ℝ))*(1-(p:ℝ)^(-α))
    refine (sum_step_cases _ A B hp.pos ?_).trans ?_
    · intro u
      by_cases hu : u.val=0
      · rw [ite_eq_left hu,localLift_zero_digit u hu,localSmoothWeight_zero_small hp (m+1) hpy]
      · rw [ite_eq_right hu]
        simp [localSmoothWeight,localExponent_step_ne_zero hp m u hu,hy,B]
    · dsimp [A,B]
      rw [hmcast,hφ,Nat.cast_add,Nat.cast_one,
        show -α*((m:ℝ)+1) = -α*(m:ℝ)+(-α) by ring,
        rpow_add hp0,
        show (1-α)*(m:ℝ) = (m:ℝ)+(-α*(m:ℝ)) by ring,
        rpow_add hp0,rpow_natCast]
      have hpw : (p:ℝ)^m≠0 := pow_ne_zero _ hp0.ne'
      field_simp [hpw,(sub_pos.mpr hp1).ne']
      ring

/-- Both fibers of the actual one-digit quotient, including modulus one. -/
theorem localPushforward_step {p : ℕ} (hp : p.Prime) (m : ℕ) (α y : ℝ) (b : ZMod (p^m)) :
    (∑ u : Fin (p^1), localSmoothWeight p (m+1) α y (localLift p m 1 b u)) =
      localSmoothWeight p m α y b := by
  by_cases hb : b=0
  · subst b
    exact localPushforward_step_zero hp m α y
  · exact localPushforward_nonzero hp α y b hb

end
end Patience.Sharp
