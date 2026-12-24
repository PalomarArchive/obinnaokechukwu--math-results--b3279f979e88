module
public import Patience.ButsonLocalWeights
public import Mathlib.Data.Nat.PrimeFin

/-! # The published multiplicative extension of the prime-power weights

Drappeau–Shao Appendix, opening of p. 294, before Lemma A.1.
The extensions are products of literal prime-power weights evaluated at
the actual residue reductions, not independent analytic inputs. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Reduction to the exact prime-power divisors in the published weight. -/
def smoothModulusWeight (q : ℕ) (α y : ℝ) (b : ZMod q) : ℝ :=
  ∏ p ∈ q.primeFactors,
    localSmoothWeight p (q.factorization p) α y ((b.val : ℕ) : ZMod (p^(q.factorization p)))

theorem smoothModulusWeight_one (α y : ℝ) (b : ZMod 1) :
    smoothModulusWeight 1 α y b = 1 := by simp [smoothModulusWeight]

theorem smoothModulusWeight_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) (α y : ℝ)
    (b : ZMod (p^m)) : smoothModulusWeight (p^m) α y b = localSmoothWeight p m α y b := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hm : m=0
  · subst m
    rw [pow_zero] at b
    have hb : b=0 := Subsingleton.elim _ _
    subst b
    simp [smoothModulusWeight,localSmoothWeight,localExponent]
  · unfold smoothModulusWeight
    rw [Nat.primeFactors_prime_pow hm hp,Finset.prod_singleton]
    have he : (p^m).factorization p = m := by simp [hp.factorization_pow]
    generalize hv : b.val=k
    rw [he, ← hv, ZMod.natCast_zmod_val]

private theorem castCRT_fst_natCast {q r : ℕ} (h : q.Coprime r) (n : ℕ) :
    ((ZMod.chineseRemainder h) (n : ZMod (q*r))).1 = (n : ZMod q) := by
  rw [map_natCast]; rfl

private theorem castCRT_snd_natCast {q r : ℕ} (h : q.Coprime r) (n : ℕ) :
    ((ZMod.chineseRemainder h) (n : ZMod (q*r))).2 = (n : ZMod r) := by
  rw [map_natCast]; rfl

theorem smoothCRT_fst_val {q r : ℕ} (h : q.Coprime r) [NeZero (q*r)]
    (b : ZMod (q*r)) : (ZMod.chineseRemainder h b).1 = (b.val : ZMod q) := by
  rw [← castCRT_fst_natCast h b.val, ZMod.natCast_zmod_val]

theorem smoothCRT_snd_val {q r : ℕ} (h : q.Coprime r) [NeZero (q*r)]
    (b : ZMod (q*r)) : (ZMod.chineseRemainder h b).2 = (b.val : ZMod r) := by
  rw [← castCRT_snd_natCast h b.val, ZMod.natCast_zmod_val]

private theorem val_reduce_twice {d q : ℕ} (hd : d∣q) [NeZero q] (n : ℕ) :
    (((n : ZMod q).val : ℕ) : ZMod d) = (n : ZMod d) := by
  let f := ZMod.castHom hd (ZMod d)
  have he := congrArg f (ZMod.natCast_zmod_val (n : ZMod q))
  simpa only [map_natCast] using he

private theorem factorization_mul_left {q r p : ℕ} (hc : q.Coprime r)
    (hp : p ∈ q.primeFactors) : (q*r).factorization p = q.factorization p := by
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hd : ¬p∣r := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hc.of_dvd_left hpd)
  rw [Nat.factorization_mul_apply_of_coprime hc,
    Nat.factorization_eq_zero_of_not_dvd hd,add_zero]

private theorem factorization_mul_right {q r p : ℕ} (hc : q.Coprime r)
    (hp : p ∈ r.primeFactors) : (q*r).factorization p = r.factorization p := by
  rw [mul_comm]
  exact factorization_mul_left hc.symm hp

/-- Literal multiplicativity of the published weight under CRT. -/
theorem smoothModulusWeight_mul {q r : ℕ} (hc : q.Coprime r)
    [NeZero q] [NeZero r] [NeZero (q*r)] (α y : ℝ) (b : ZMod (q*r)) :
    smoothModulusWeight (q*r) α y b =
      smoothModulusWeight q α y (ZMod.chineseRemainder hc b).1 *
      smoothModulusWeight r α y (ZMod.chineseRemainder hc b).2 := by
  classical
  unfold smoothModulusWeight
  rw [Nat.primeFactors_mul (NeZero.ne q) (NeZero.ne r),
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hc),smoothCRT_fst_val hc,smoothCRT_snd_val hc]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [factorization_mul_left hc hp,
      val_reduce_twice (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (NeZero.ne q)).2 le_rfl) b.val]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [factorization_mul_right hc hp,
      val_reduce_twice (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (NeZero.ne r)).2 le_rfl) b.val]

end
end Patience.Sharp
