module
public import Patience.ButsonLocalConductorSum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Degree-one prime-power cancellation in Appendix Lemma A.4

In degree one the complete classical sums vanish at all positive
primitive conductors. Grouping by the last radix digit exhibits that
cancellation directly on the weighted wave: all nonzero lower fibers
vanish, and the final fiber contributes its zero weight minus the common
weight of its nonzero digits. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private def digitClass (p : ℕ) (u : Fin (p^1)) : ZMod (p^1) := u.val

private theorem digitClass_val {p : ℕ} (hp : p.Prime) (u : Fin (p^1)) :
    (digitClass p u).val = u.val := by
  let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact ZMod.val_natCast_of_lt u.isLt

private theorem finEquiv_val {n : ℕ} [NeZero n] (u : Fin n) :
    (ZMod.finEquiv n u).val = u.val := by
  cases n with
  | zero => exact u.elim0
  | succ n => rfl

private theorem digitEquiv_apply {p : ℕ} (hp : p.Prime) (u : Fin (p^1)) :
    let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ZMod.finEquiv (p^1) u = digitClass p u := by
  let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  change ZMod.finEquiv (p^1) u = digitClass p u
  apply ZMod.val_injective (p^1)
  rw [digitClass_val hp,finEquiv_val]

private theorem digitPhase {p : ℕ} (hp : p.Prime) (m : ℕ)
    (a : ZMod (p^(m+1))) (u : Fin (p^1))
    [NeZero (p^(m+1))] [NeZero (p^1)] :
    ZMod.stdAddChar (a * ((p^m*u.val : ℕ) : ZMod (p^(m+1)))) =
      ZMod.stdAddChar ((a.val : ZMod (p^1)) * digitClass p u) := by
  have hx : a * ((p^m*u.val : ℕ) : ZMod (p^(m+1))) =
      ((p^m*(a.val*u.val) : ℕ) : ZMod (p^(m+1))) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    ring
  rw [hx,show (a.val : ZMod (p^1)) * digitClass p u =
      ((a.val*u.val : ℕ) : ZMod (p^1)) by simp [digitClass]]
  have expNat (d n : ℕ) [NeZero d] : ZMod.stdAddChar (n : ZMod d) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*n/d) := by
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=d) (n:ℤ))
  rw [expNat, expNat]
  simp only [Nat.cast_mul,Nat.cast_pow]
  congr 1
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [pow_succ (p:ℂ) m, pow_one (p:ℂ)]
  field_simp

private theorem digitChar_zero_sum {p : ℕ} (hp : p.Prime) (m : ℕ)
    (a : ZMod (p^(m+1))) (ha : ¬ p ∣ a.val) [NeZero (p^1)] :
    (∑ u : Fin (p^1), ZMod.stdAddChar ((a.val : ZMod (p^1)) * digitClass p u)) = 0 := by
  have hn : (a.val : ZMod (p^1)) ≠ 0 := by
    simpa [pow_one, ZMod.natCast_eq_zero_iff] using ha
  simp_rw [← digitEquiv_apply hp]
  let f (u : ZMod (p^1)) := ZMod.stdAddChar ((a.val : ZMod (p^1)) * u)
  change (∑ u, f ((ZMod.finEquiv (p^1)).toEquiv u)) = 0
  rw [(ZMod.finEquiv (p^1)).toEquiv.sum_comp f]
  unfold f
  simp [mul_comm (a.val : ZMod (p^1)), AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), hn]

private theorem weight_lift_const_nonzero {p : ℕ} (hp : p.Prime) (m : ℕ) (α y : ℝ)
    (b : ZMod (p^m)) (hb : b≠0) (u : Fin (p^1)) :
    localSmoothWeight p (m+1) α y (localLift p m 1 b u) =
      localSmoothWeight p m α y b / (p:ℝ) := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply (eq_div_iff hp').2
  rw [mul_comm, ← pow_one (p:ℝ)]
  exact localSmoothWeight_lift_nonzero hp α y b hb u

private theorem localExponent_zeroFiber_nonzero {p : ℕ} (hp : p.Prime) (m : ℕ)
    (u : Fin (p^1)) (hu : u.val≠0) :
    localExponent p (m+1) (localLift p m 1 0 u) = m := by
  have hu' : u.val < p := by simpa using u.isLt
  have hnot : ¬ p ∣ u.val := fun hd => hu (Nat.eq_zero_of_dvd_of_lt hd hu')
  have hg : Nat.gcd u.val p = 1 := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have he : Nat.gcd (localLift p m 1 0 u).val (p^(m+1)) = p^m := by
    rw [localLift_val hp, ZMod.val_zero, zero_add]
    conv_lhs => arg 2; rw [pow_succ]
    rw [Nat.gcd_mul_left,hg,mul_one]
  simp [localExponent, he, Nat.Prime.factorization_pow hp]

/-- Common weight of the nonzero members of the last residue fiber. -/
def localPenultimateWeight (p m : ℕ) (α y : ℝ) : ℝ :=
  if y < (p:ℝ) then
    if m=0 then (Nat.totient (p^(m+1)) : ℝ)⁻¹ else 0
  else
    (Nat.totient (p^(m+1)) : ℝ)⁻¹ * (p:ℝ)^((1-α)*(m:ℝ)) * (1-(p:ℝ)^(-α))

/-- At a primitive frequency the source weighted wave is the terminal
weight minus the common weight of the penultimate valuation stratum. -/
theorem localSmoothWave_primitive_weight_sub {p : ℕ} (hp : p.Prime) (m : ℕ)
    (α y : ℝ) (a : ZMod (p^(m+1))) [NeZero (p^(m+1))] (ha : ¬ p ∣ a.val) :
    localSmoothWave p (m+1) α y a =
      (localSmoothWeight p (m+1) α y 0 : ℂ) - (localPenultimateWeight p m α y : ℂ) := by
  classical
  let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let C (u : Fin (p^1)) := ZMod.stdAddChar ((a.val : ZMod (p^1)) * digitClass p u)
  have hc : (∑ u, C u) = 0 := digitChar_zero_sum hp m a ha
  let w (b : ZMod (p^m)) (u : Fin (p^1)) :=
    (localSmoothWeight p (m+1) α y (localLift p m 1 b u) : ℂ)
  have hphase (b : ZMod (p^m)) (u : Fin (p^1)) :
      ZMod.stdAddChar (a * localLift p m 1 b u) =
        ZMod.stdAddChar (a * (b.val : ZMod (p^(m+1)))) * C u := by
    rw [show a * localLift p m 1 b u =
      a * (b.val : ZMod (p^(m+1))) + a * ((p^m*u.val : ℕ) : ZMod (p^(m+1))) by
      simp [localLift, mul_add], AddChar.map_add_eq_mul, digitPhase hp]
  have hb0 (b : ZMod (p^m)) (hb : b≠0) :
      (∑ u, w b u * (ZMod.stdAddChar (a * (b.val : ZMod (p^(m+1)))) * C u)) = 0 := by
    simp only [w,weight_lift_const_nonzero hp m α y b hb, ← mul_assoc, ← Finset.mul_sum, hc, mul_zero]
  let u0 : Fin (p^1) := ⟨0, pow_pos hp.pos _⟩
  have hC0 : C u0 = 1 := by simp [C, u0, digitClass]
  have hdiff (u : Fin (p^1)) :
      w 0 u = (localPenultimateWeight p m α y : ℂ) +
        (if u=u0 then (localSmoothWeight p (m+1) α y 0 : ℂ) -
          (localPenultimateWeight p m α y : ℂ) else 0) := by
    by_cases h : u=u0
    · subst u
      simp [w, u0, localLift]
    · have hu : u.val≠0 := fun h' => h (Fin.ext h')
      simp [h, w, localSmoothWeight, localPenultimateWeight,
        localExponent_zeroFiber_nonzero hp m u hu]
  unfold localSmoothWave
  rw [← (localRadixEquiv p m 1 hp).sum_comp _, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [localRadixEquiv_apply hp, hphase]
  change (∑ b : ZMod (p^m), ∑ u, w b u *
    (ZMod.stdAddChar (a * (b.val : ZMod (p^(m+1)))) * C u)) = _
  rw [Finset.sum_eq_single 0]
  · simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,AddChar.map_zero_eq_one,one_mul,hdiff,
      add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hc,mul_zero,zero_add]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hC0,mul_one]
  · intro b _ hb
    exact hb0 b hb
  · simp

end
end Patience.Sharp
