module
public import Patience.ButsonLocalConductor

/-! # The prime-power conductor split in Appendix Lemma A.3

Frequencies divisible by p are precisely the lifts from one smaller
level; the complementary frequencies have conductor p^(m+1).
Repeated splitting gives the sum over every prime-power conductor. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

def localFrequencyTerm (p m N : ℕ) (hp : p.Prime) (α y : ℝ) (a : ZMod (p^m)) : ℂ :=
  letI : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  ZMod.stdAddChar (a * (-(N : ZMod (p^m)))) * (localSmoothWave p m α y a)^3

/-- The primitive-frequency sum at positive exponent, and the unique
constant block at modulus one. -/
def localConductorTerm (p m N : ℕ) (hp : p.Prime) (α y : ℝ) : ℂ :=
  if m=0 then 1
  else
    letI : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∑ a ∈ (Finset.univ : Finset (ZMod (p^m))).filter (fun a => ¬ p ∣ a.val),
      localFrequencyTerm p m N hp α y a

private theorem localFrequencyTerm_scale {p : ℕ} (hp : p.Prime) (m l N : ℕ)
    (α y : ℝ) (a : ZMod (p^m)) :
    localFrequencyTerm p (m+l) N hp α y (localScaleFrequency p m l a) =
      localFrequencyTerm p m N hp α y a := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^(m+l)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact localSmoothContribution_scale hp m l N α y a

/-- Scaling by p embeds exactly the frequencies divisible by p at the
next level, rather than assuming an abstract partition. -/
def localImprimitiveEmbedding {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ZMod (p^m) ↪ ZMod (p^(m+1)) :=
  ⟨localScaleFrequency p m 1, by
    intro a b h
    let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    apply ZMod.val_injective (p^m)
    have hval := congrArg ZMod.val h
    rw [localScaleFrequency_val hp,localScaleFrequency_val hp,pow_one] at hval
    exact Nat.eq_of_mul_eq_mul_left hp.pos hval⟩

theorem localImprimitiveEmbedding_image {p : ℕ} (hp : p.Prime) (m : ℕ)
    [NeZero (p^m)] [NeZero (p^(m+1))] :
    Finset.univ.map (localImprimitiveEmbedding hp m) =
      (Finset.univ : Finset (ZMod (p^(m+1)))).filter (fun a => p∣a.val) := by
  classical
  ext a
  simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨b,rfl⟩
    change p∣(localScaleFrequency p m 1 b).val
    rw [localScaleFrequency_val hp,pow_one]
    exact dvd_mul_right _ _
  · rintro ⟨b,hb⟩
    have hlt : b<p^m := by
      apply (Nat.mul_lt_mul_left hp.pos).mp
      calc
        p*b = a.val := hb.symm
        _ < p^(m+1) := a.val_lt
        _ = p*p^m := pow_succ' _ _
    refine ⟨(b:ZMod (p^m)),ZMod.val_injective (p^(m+1)) ?_⟩
    change (localScaleFrequency p m 1 (b:ZMod (p^m))).val=a.val
    rw [localScaleFrequency_val hp,pow_one,ZMod.val_natCast_of_lt hlt,← hb]

private theorem localFrequencySum_eq_density {p : ℕ} (hp : p.Prime) (m N : ℕ) (α y : ℝ)
    [NeZero (p^m)] :
    (∑ a : ZMod (p^m), localFrequencyTerm p m N hp α y a) =
      (localSmoothDensity p m N hp α y : ℂ) :=
  (localSmoothDensity_fourier p m N hp α y).symm

/-- The exact one-level recurrence for the powered local density. -/
theorem localSmoothDensity_conductor_succ {p : ℕ} (hp : p.Prime) (m N : ℕ) (α y : ℝ) :
    (localSmoothDensity p (m+1) N hp α y : ℂ) =
      (localSmoothDensity p m N hp α y : ℂ)+localConductorTerm p (m+1) N hp α y := by
  classical
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := localFrequencyTerm p (m+1) N hp α y
  let S := (Finset.univ : Finset (ZMod (p^(m+1))))
  let P (a : ZMod (p^(m+1))) := p∣a.val
  have hl : (∑ a ∈ S.filter P, f a) = (localSmoothDensity p m N hp α y : ℂ) := by
    rw [show S.filter P = _ from (localImprimitiveEmbedding_image hp m).symm,Finset.sum_map]
    change (∑ a : ZMod (p^m), localFrequencyTerm p (m+1) N hp α y (localScaleFrequency p m 1 a)) = _
    simp_rw [localFrequencyTerm_scale hp]
    exact localFrequencySum_eq_density hp m N α y
  rw [← localFrequencySum_eq_density hp (m+1),localConductorTerm,ite_eq_right (Nat.succ_ne_zero m)]
  change (∑ a ∈ S, f a)=(localSmoothDensity p m N hp α y : ℂ) + ∑ a ∈ S.filter (fun a => ¬ P a), f a
  rw [← hl]
  exact (Finset.sum_filter_add_sum_filter_not S P f).symm

/-- The modulus-one contribution is exactly one, in both prime branches. -/
theorem localSmoothDensity_modulus_one {p : ℕ} (hp : p.Prime) (N : ℕ) (α y : ℝ) :
    localSmoothDensity p 0 N hp α y = 1 := by
  let _ : NeZero (p^0) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hw (a : ZMod (p^0)) : localSmoothWeight p 0 α y a = 1 := by
    have h : a=0 := by
      have hz : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact hz.elim a 0
    rw [h]
    simp [localSmoothWeight,localExponent_zero hp]
  rw [localSmoothDensity_pairs]
  simp_rw [hw]
  simp only [mul_one,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_one,pow_zero]

/-- Appendix Lemma A.3 at an actual prime-power modulus, with the
constant mode displayed as the modulus-one term. -/
theorem localSmoothDensity_conductor_sum {p : ℕ} (hp : p.Prime) (m N : ℕ) (α y : ℝ) :
    (localSmoothDensity p m N hp α y : ℂ) =
      ∑ j ∈ Finset.range (m+1), localConductorTerm p j N hp α y := by
  induction m with
  | zero => simp [localConductorTerm,localSmoothDensity_modulus_one hp]
  | succ m ih =>
      rw [localSmoothDensity_conductor_succ hp m,ih]
      exact (Finset.sum_range_succ _ (m+1)).symm

end
end Patience.Sharp
