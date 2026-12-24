module
public import Patience.ButsonMajorCharacterPrincipal
public import Patience.ButsonMajorMoebiusGlobal

/-! # Exact complete gcd fibers for the source principal coefficient -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Multiplication by d reindexes the actual complete gcd stratum
with the units of the reduced modulus q/d. The phase keeps the
actual signed residue a. -/
theorem smoothMajorCompleteGcdFiber_gauss (q d a : ℕ) [NeZero q]
    (hd : d∈q.divisors) [NeZero (q/d)] :
    (∑ b ∈ (Finset.univ : Finset (ZMod q)).filter (fun b => Nat.gcd b.val q=d),
      ZMod.stdAddChar ((a:ZMod q)*b)) =
        smoothDirichletGauss (q/d) (a:ZMod (q/d)) 1 := by
  classical
  let m := q/d
  let _ : NeZero m := ⟨NeZero.ne (q/d)⟩
  have hq : q≠0 := NeZero.ne q
  have hd₀ : 0<d := Nat.pos_of_mem_divisors hd
  have hdm : d*m=q := by simpa [m,mul_comm] using Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [smoothDirichletGauss_principal]
  symm
  let f (u : (ZMod m)ˣ) : ZMod q := ((d*(u:ZMod m).val:ℕ):ZMod q)
  have hf (u : (ZMod m)ˣ) : (f u).val=d*(u:ZMod m).val := by
    unfold f
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [← hdm]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hd₀
  apply Finset.sum_bij (fun u _ => f u)
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hf,← hdm,Nat.gcd_mul_left]
    have huc : (u:ZMod m).val.Coprime m := by
      rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
      exact u.isUnit
    rw [show Nat.gcd (u:ZMod m).val m=1 from huc,mul_one]
  · intro u _ v _ h
    apply Units.ext
    apply ZMod.val_injective m
    exact Nat.eq_of_mul_eq_mul_left hd₀ (by simpa only [hf] using congrArg ZMod.val h)
  · intro b hb
    have hbG := (Finset.mem_filter.mp hb).2
    have hdb : d∣b.val := hbG ▸ Nat.gcd_dvd_left b.val q
    obtain ⟨w,hw⟩ := hdb
    have hw₀ : w<m := by
      have h := ZMod.val_lt b
      rw [hw,← hdm] at h
      exact Nat.lt_of_mul_lt_mul_left h
    have hwC : w.Coprime m := by
      rw [hw,← hdm,Nat.gcd_mul_left] at hbG
      exact Nat.eq_of_mul_eq_mul_left hd₀ (hbG.trans (mul_one d).symm)
    have hwU : IsUnit (w:ZMod m) := (ZMod.isUnit_iff_coprime w m).mpr hwC
    refine ⟨hwU.unit,Finset.mem_univ _,?_⟩
    apply ZMod.val_injective q
    rw [hf,hwU.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt hw₀,hw]
  · intro u _
    have hu : ((u:ZMod m).val:ZMod m)=(u:ZMod m) := ZMod.natCast_zmod_val _
    rw [← hu]
    unfold f
    rw [← Nat.cast_mul,← Nat.cast_mul]
    have hA (k v : ℕ) [NeZero v] : ZMod.stdAddChar (k:ZMod v)=
        Complex.exp (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/(v:ℂ)) := by
      rw [show (k:ZMod v)=((k:ℤ):ZMod v) by simp,ZMod.stdAddChar_coe]
      push_cast
      ring
    rw [hA,hA]
    congr 1
    push_cast
    change 2*(Real.pi:ℂ)*Complex.I*((a:ℂ)*((u:ZMod m).val:ℂ))/(m:ℂ) =
      2*(Real.pi:ℂ)*Complex.I*((a:ℂ)*((d:ℂ)*((u:ZMod m).val:ℂ)))/(q:ℂ)
    have hqCast : (q:ℂ)=(d:ℂ)*(m:ℂ) := by exact_mod_cast hdm.symm
    rw [hqCast]
    have hm : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hdn : (0:ℝ)<d := by exact_mod_cast hd₀
    field_simp

/-- At cutoff zero, the sole actual divisor mass is at one. -/
theorem smoothMajorDivisorMass_zero_cutoff (α : ℝ) (d : ℕ) :
    smoothMajorDivisorMass α 0 d = if d=1 then 1 else 0 := by
  by_cases hd : d=0
  · simp [hd,smoothMajorDivisorMass]
  by_cases hd₁ : d=1
  · simp [hd₁,smoothMajorDivisorMass]
  have hdf : ∃ p, p.Prime ∧ p∣d := Nat.exists_prime_and_dvd hd₁
  obtain ⟨p,hp,hpd⟩ := hdf
  have hj : p∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hbad : ¬ (d≠0 ∧ ∀ p ∈ d.primeFactors, (p:ℝ)≤0) :=
    fun h => (not_le_of_gt hp₀) (h.2 p hj)
  simp only [smoothMajorDivisorMass,ite_eq_right hbad,ite_eq_right hd₁]

/-- With no allowed primes, the exact normalized modulus wave is
the principal Gauss sum divided by the genuine unit-group size. -/
theorem smoothModulusWave_zero_cutoff_gauss (q a : ℕ) [NeZero q] (α : ℝ) :
    smoothModulusWave q α 0 (a:ZMod q) =
      (q.totient:ℂ)⁻¹*smoothDirichletGauss q (a:ZMod q) 1 := by
  rw [← smoothMajorSourceCoefficient_eq_wave]
  unfold smoothMajorSourceCoefficient
  simp_rw [smoothMajorDivisorMass_zero_cutoff]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.div_one,one_mul]
    rw [Finset.sum_eq_single 1]
    · simp only [ite_true,ArithmeticFunction.moebius_apply_one,Int.cast_one,mul_one,Complex.ofReal_inv,
        Complex.ofReal_natCast]
      rw [smoothDirichletGauss_principal]
      congr 1
      symm
      apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q))
      · intro u _
        refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
        have hu : IsUnit (((u:ZMod q).val:ℕ):ZMod q) := by rw [ZMod.natCast_zmod_val]; exact u.isUnit
        exact (ZMod.isUnit_iff_coprime _ _).mp hu
      · intro u _ v _ he
        exact Units.ext he
      · intro b hb
        have h := (ZMod.isUnit_iff_coprime b.val q).mpr (Finset.mem_filter.mp hb).2
        rw [ZMod.natCast_zmod_val] at h
        exact ⟨h.unit,mem_univ _,h.unit_spec⟩
      · intro _ _
        rfl
    · intro r _ hr
      simp [hr]
    · simp [Nat.one_mem_divisors.mpr (NeZero.ne q)]
  · intro d _ hd
    apply Finset.sum_eq_zero
    intro r _
    have h : d*r≠1 := fun h => hd (Nat.dvd_one.mp (h ▸ dvd_mul_right d r))
    simp [h]
  · simp [Nat.one_mem_divisors.mpr (NeZero.ne q)]

end
end Patience.Sharp
