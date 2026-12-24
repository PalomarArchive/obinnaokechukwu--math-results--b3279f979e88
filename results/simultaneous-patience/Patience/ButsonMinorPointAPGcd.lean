module
public import Patience.ButsonMinorPointAPCount

/-! # Exact gcd normalization of Harper's smooth progression

The closing step of Smooth Numbers Result 3 is an exact count
identity, dividing the argument, interval, residue and modulus by
gcd(a,q). The finite smooth cutoff and empty nonsmooth case remain
explicit. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- If a divisor of both a and q is not smooth, there cannot be a
smooth integer in the progression. -/
theorem minorSmoothProgression_eq_empty_of_prime {X a q d p : ℕ} {y B Z : ℝ}
    (hda : d∣a) (hdq : d∣q) (hp : p.Prime) (hpd : p∣d) (hpy : y<(p:ℝ)) :
    minorSmoothProgression X y B Z a q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hs,_,_,hmod⟩ := Finset.mem_filter.mp hn
  have hdn : d∣n := Nat.modEq_zero_iff_dvd.1 ((hmod.of_dvd hdq).trans hda.modEq_zero_nat)
  exact (not_le_of_gt hpy) ((mem_friables_iff.mp hs).2.2 p hp (hpd.trans hdn))

/-- Equality of actual counts after cancelling a smooth common
divisor. Specialize to gcd(a,q) to obtain the reduced residue. -/
theorem minorSmoothProgression_card_div (X : ℕ) {a q d : ℕ} {y B Z : ℝ}
    (hd : 0<d) (hda : d∣a) (hdq : d∣q)
    (hds : ∀ p : ℕ, p.Prime → p∣d → (p:ℝ)≤y) :
    (minorSmoothProgression X y B Z a q).card =
      (minorSmoothProgression (X/d) y (B/(d:ℝ)) (Z/(d:ℝ)) (a/d) (q/d)).card := by
  classical
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have haeq : d*(a/d) = a := Nat.mul_div_cancel' hda
  have hqeq : d*(q/d) = q := Nat.mul_div_cancel' hdq
  have hmap (n : ℕ) :
      d*n∈minorSmoothProgression X y B Z a q ↔
        n∈minorSmoothProgression (X/d) y (B/(d:ℝ)) (Z/(d:ℝ)) (a/d) (q/d) := by
    have hband₁ : B≤((d*n:ℕ):ℝ) ↔ B/(d:ℝ)≤(n:ℝ) := by
      rw [Nat.cast_mul, (div_le_iff₀ hd0), mul_comm (n:ℝ)]
    have hband₂ : ((d*n:ℕ):ℝ)≤B+Z ↔ (n:ℝ)≤B/(d:ℝ)+Z/(d:ℝ) := by
      rw [← add_div, (le_div_iff₀ hd0), Nat.cast_mul, mul_comm (n:ℝ)]
    have hdiv : d*n≤X ↔ n≤X/d := by rw [Nat.le_div_iff_mul_le hd, mul_comm n]
    have hmod : d*n ≡ a [MOD q] ↔ n ≡ a/d [MOD q/d] := by
      simpa only [haeq,hqeq] using
        (Nat.ModEq.mul_left_cancel_iff' (Nat.ne_of_gt hd) :
          d*n ≡ d*(a/d) [MOD d*(q/d)] ↔ n ≡ a/d [MOD q/d])
    refine ⟨?_,?_⟩
    · intro hn
      obtain ⟨hS,h₁,h₂,hr⟩ := Finset.mem_filter.mp hn
      obtain ⟨hX,hh,hp⟩ := mem_friables_iff.mp hS
      exact Finset.mem_filter.mpr ⟨mem_friables_iff.mpr
        ⟨hdiv.mp hX,Nat.pos_of_mul_pos_left hh,fun p hP hpn => hp p hP (dvd_mul_of_dvd_right hpn d)⟩,
        hband₁.mp h₁,hband₂.mp h₂,hmod.mp hr⟩
    · intro hn
      obtain ⟨hS,h₁,h₂,hr⟩ := Finset.mem_filter.mp hn
      obtain ⟨hX,hh,hp⟩ := mem_friables_iff.mp hS
      exact Finset.mem_filter.mpr ⟨mem_friables_iff.mpr
        ⟨hdiv.mpr hX,Nat.mul_pos hd hh,fun p hP hpn =>
          ((Nat.Prime.dvd_mul hP).1 hpn).elim (hds p hP) (hp p hP)⟩,
        hband₁.mpr h₁,hband₂.mpr h₂,hmod.mpr hr⟩
  symm
  refine Finset.card_bij (fun n _ => d*n) (fun n hn => (hmap n).2 hn)
    (fun n _ m _ hnm => Nat.eq_of_mul_eq_mul_left hd hnm) ?_
  intro n hn
  have hr := (Finset.mem_filter.mp hn).2.2.2
  have hdn : d∣n := Nat.modEq_zero_iff_dvd.1 ((hr.of_dvd hdq).trans hda.modEq_zero_nat)
  obtain ⟨m,rfl⟩ := hdn
  exact ⟨m,(hmap m).1 hn,rfl⟩

/-- The exact gcd quotient is a reduced class and preserves the
actual count when the gcd is smooth. -/
theorem minorSmoothProgression_card_gcd (X : ℕ) {a q : ℕ} {y B Z : ℝ}
    (hq : 0<q) (hds : ∀ p : ℕ, p.Prime → p∣a.gcd q → (p:ℝ)≤y) :
    let d := a.gcd q
    (a/d).Coprime (q/d) ∧
      (minorSmoothProgression X y B Z a q).card =
      (minorSmoothProgression (X/d) y (B/(d:ℝ)) (Z/(d:ℝ)) (a/d) (q/d)).card := by
  let d := a.gcd q
  have hd : 0<d := Nat.gcd_pos_of_pos_right a hq
  exact ⟨Nat.coprime_div_gcd_div_gcd hd,
    minorSmoothProgression_card_div X hd (Nat.gcd_dvd_left a q) (Nat.gcd_dvd_right a q) hds⟩

end
end Patience.Sharp
