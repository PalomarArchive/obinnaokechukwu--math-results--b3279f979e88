module
public import Patience.ButsonModulusWeight
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Group.Units.Equiv

/-! # The two different CRT parametrizations in the source Appendix

Residues use the ordinary CRT. Frequencies a,b modulo q,r are lifted
as ar+bq modulo qr, exactly as in the multiplicativity identity
before Lemma A.3. No coprime condition on residues is imposed. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

def smoothFrequencyCRT {q r : ℕ} (h : q.Coprime r) : (ZMod q × ZMod r) ≃ ZMod (q*r) :=
  (Equiv.prodCongr (Units.mulLeft (ZMod.unitOfCoprime r h.symm))
    (Units.mulLeft (ZMod.unitOfCoprime q h))).trans (ZMod.chineseRemainder h).symm.toEquiv

theorem smoothFrequencyCRT_apply {q r : ℕ} (h : q.Coprime r) [NeZero q] [NeZero r]
    (a : ZMod q) (b : ZMod r) :
    smoothFrequencyCRT h (a,b) =
      ((a.val*r+b.val*q : ℕ) : ZMod (q*r)) := by
  apply (ZMod.chineseRemainder h).injective
  rw [map_natCast]
  change (ZMod.chineseRemainder h)
      ((ZMod.chineseRemainder h).symm
        (↑(ZMod.unitOfCoprime r h.symm) * a, ↑(ZMod.unitOfCoprime q h) * b)) = _
  rw [RingEquiv.apply_symm_apply]
  ext <;> simp [Nat.cast_add,Nat.cast_mul,mul_comm]

theorem smoothFrequencyCRT_isUnit {q r : ℕ} (h : q.Coprime r)
    (a : ZMod q) (b : ZMod r) :
    IsUnit (smoothFrequencyCRT h (a,b)) ↔ IsUnit a ∧ IsUnit b := by
  let x : ZMod q × ZMod r :=
    ((ZMod.unitOfCoprime r h.symm).val * a, (ZMod.unitOfCoprime q h).val * b)
  have he : smoothFrequencyCRT h (a,b) = (ZMod.chineseRemainder h).symm x := rfl
  rw [he, isUnit_map_iff (ZMod.chineseRemainder h).symm x,Prod.isUnit_iff]
  dsimp only [x]
  rw [mul_comm _ a,mul_comm _ b,Units.isUnit_mul_units,Units.isUnit_mul_units]

private theorem castChar_nat {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = Complex.exp (2*(Real.pi:ℂ)*Complex.I*n/q) := by
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=q) (n:ℤ))

/-- The exact phase identity for all residues, including the target −N. -/
theorem smoothFrequencyCRT_character {q r : ℕ} (h : q.Coprime r)
    [NeZero q] [NeZero r] [NeZero (q*r)] (a : ZMod q) (b : ZMod r)
    (z : ZMod (q*r)) :
    ZMod.stdAddChar (smoothFrequencyCRT h (a,b) * z) =
      ZMod.stdAddChar (a * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar (b * (ZMod.chineseRemainder h z).2) := by
  rw [smoothFrequencyCRT_apply, smoothCRT_fst_val h, smoothCRT_snd_val h]
  have hL : ((a.val*r+b.val*q : ℕ) : ZMod (q*r))*z =
      ((a.val*r+b.val*q)*z.val : ℕ) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
  have hA : a * (z.val : ZMod q) = (a.val*z.val : ℕ) := by simp
  have hB : b * (z.val : ZMod r) = (b.val*z.val : ℕ) := by simp
  rw [hL,hA,hB,castChar_nat,castChar_nat,castChar_nat,← Complex.exp_add]
  congr 1
  push_cast
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hr : (r:ℂ)≠0 := by exact_mod_cast NeZero.ne r
  field_simp

end
end Patience.Sharp
