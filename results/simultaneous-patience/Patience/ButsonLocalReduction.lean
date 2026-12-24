module
public import Patience.ButsonLocalWeights

/-! # Prime-power reduction of the actual source weights

The representatives are the ordinary radix fibers in Drappeau–Shao
Appendix Lemma A.2, with the lower modulus allowed to be one. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

def localLift (p m l : ℕ) (b : ZMod (p^m)) (u : Fin (p^l)) : ZMod (p^(m+l)) :=
  ((b.val+p^m*u.val : ℕ) : ZMod (p^(m+l)))

theorem localLift_val {p : ℕ} (hp : p.Prime) (m l : ℕ)
    (b : ZMod (p^m)) (u : Fin (p^l)) :
    (localLift p m l b u).val = b.val+p^m*u.val := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply ZMod.val_natCast_of_lt
  rw [pow_add]
  calc
    _ < p^m + p^m*u.val := Nat.add_lt_add_right b.val_lt _
    _ = p^m*(u.val+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ u.isLt

theorem localLift_reduce (p m l : ℕ) (hp : p.Prime)
    (b : ZMod (p^m)) (u : Fin (p^l)) :
    ZMod.castHom (show p^m ∣ p^(m+l) by rw [pow_add]; exact dvd_mul_right _ _) (ZMod (p^m))
      (localLift p m l b u) = b := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [localLift,map_natCast]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
    ZMod.natCast_zmod_val]

/-- A nonzero lower residue has valuation strictly below the lower exponent. -/
theorem localExponent_lt_of_ne_zero {p m : ℕ} (hp : p.Prime)
    (b : ZMod (p^m)) (hb : b≠0) : localExponent p m b<m := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨hv,hg⟩ := localExponent_spec hp b
  have hne : localExponent p m b≠m := by
    intro h
    rw [h] at hg
    have hd := (Nat.gcd_eq_right_iff_dvd).mp hg
    exact hb ((ZMod.val_eq_zero b).mp (Nat.eq_zero_of_dvd_of_lt hd b.val_lt))
  exact lt_of_le_of_ne hv hne

/-- The gcd valuation does not change anywhere in a nonzero lower fiber. -/
theorem localExponent_lift_of_ne_zero {p m l : ℕ} (hp : p.Prime) (b : ZMod (p^m))
    (hb : b≠0) (u : Fin (p^l)) :
    localExponent p (m+l) (localLift p m l b u)=localExponent p m b := by
  let A := (localLift p m l b u).val
  let w := localExponent p (m+l) (localLift p m l b u)
  let v := localExponent p m b
  have hv : v<m := localExponent_lt_of_ne_zero hp b hb
  have hw : Nat.gcd A (p^(m+l))=p^w := (localExponent_spec hp _).2
  have hvg : Nat.gcd b.val (p^m)=p^v := (localExponent_spec hp b).2
  have hAm : Nat.gcd A (p^m)=p^v := by
    dsimp [A]
    rw [localLift_val hp, Nat.gcd_add_mul_left_left, hvg]
  have hstep : Nat.gcd (p^w) (p^m)=p^v := by
    have hd : p^m ∣ p^(m+l) := by rw [pow_add]; exact dvd_mul_right _ _
    rw [← hw, Nat.gcd_assoc A (p^(m+l)) (p^m), Nat.gcd_eq_right hd, hAm]
  have hwm : w≤m := by
    by_contra! h
    rw [Nat.gcd_eq_right (Nat.pow_dvd_pow _ h.le)] at hstep
    have he : m≤v := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hstep ▸ dvd_refl _)
    omega
  rw [Nat.gcd_eq_left (Nat.pow_dvd_pow _ hwm)] at hstep
  apply le_antisymm
  · exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hstep ▸ dvd_refl _)
  · exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hstep.symm ▸ dvd_refl _)

private theorem localTotient_high {p m l : ℕ} (hp : p.Prime) (hm : 0<m) :
    Nat.totient (p^(m+l))=p^l*Nat.totient (p^m) := by
  rw [Nat.totient_prime_pow hp (by omega : 0<m+l), Nat.totient_prime_pow hp hm,
    show m+l-1=l+(m-1) by omega,pow_add,mul_assoc]

/-- The lower nonzero fiber has constant weight upstairs, scaled by its
cardinality p^l. This is the first case in the source proof of A.2. -/
theorem localSmoothWeight_lift_nonzero {p m l : ℕ} (hp : p.Prime)
    (α y : ℝ) (b : ZMod (p^m)) (hb : b≠0) (u : Fin (p^l)) :
    (p:ℝ)^l * localSmoothWeight p (m+l) α y (localLift p m l b u) =
      localSmoothWeight p m α y b := by
  have hv := localExponent_lt_of_ne_zero hp b hb
  have hi := localExponent_lift_of_ne_zero hp b hb u
  have hm : 0<m := by omega
  have hpm : (0:ℝ)<(p:ℝ)^l := pow_pos (by exact_mod_cast hp.pos) _
  have ht : (0:ℝ)<(Nat.totient (p^m):ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos _)
  have hg : (Nat.totient (p^(m+l)):ℝ)=(p:ℝ)^l*(Nat.totient (p^m):ℝ) := by
    rw [localTotient_high hp hm,Nat.cast_mul,Nat.cast_pow]
  have hcancel : (p:ℝ)^l * ((p:ℝ)^l*(Nat.totient (p^m):ℝ))⁻¹ =
      (Nat.totient (p^m):ℝ)⁻¹ := by field_simp
  simp only [localSmoothWeight,hi,ite_eq_left hv,ite_eq_left (by omega : localExponent p m b < m+l),hg]
  split_ifs with hpy hv0
  · exact hcancel
  · rw [mul_zero]
  · simpa only [mul_assoc] using congrArg
      (fun t : ℝ => t*((p:ℝ)^((1-α)*(localExponent p m b:ℝ)))*(1-(p:ℝ)^(-α))) hcancel

theorem localPushforward_nonzero {p m l : ℕ} (hp : p.Prime)
    (α y : ℝ) (b : ZMod (p^m)) (hb : b≠0) :
    (∑ u : Fin (p^l), localSmoothWeight p (m+l) α y (localLift p m l b u)) =
      localSmoothWeight p m α y b := by
  have hp0 : (0:ℝ)<(p:ℝ)^l := pow_pos (by exact_mod_cast hp.pos) _
  have hh (u : Fin (p^l)) :
      localSmoothWeight p (m+l) α y (localLift p m l b u) =
        localSmoothWeight p m α y b / (p:ℝ)^l :=
    (eq_div_iff hp0.ne').2 (by rw [mul_comm]; exact localSmoothWeight_lift_nonzero hp α y b hb u)
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  field_simp

end
end Patience.Sharp
