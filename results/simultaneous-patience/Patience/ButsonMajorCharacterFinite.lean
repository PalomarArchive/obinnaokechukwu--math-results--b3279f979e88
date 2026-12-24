module
public import Patience.ButsonMajorMoebiusGlobal
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Dirichlet orthogonality in the degree-one source decomposition

Drappeau–Shao §4.1, proof of Proposition 4.3. The character factor
in the Gauss coefficient is evaluated at the inverse unit, so the
remaining weighted friable coefficient uses χ, not its inverse. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The source degree-one Gauss coefficient modulo m. -/
def smoothDirichletGauss (m : ℕ) [NeZero m] (a : ZMod m)
    (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ b : (ZMod m)ˣ, ZMod.stdAddChar (a*(b:ZMod m))*χ ((b:ZMod m)⁻¹)

/-- The source Fourier expansion on the unit stratum, with the exact
denominator and zero off the unit group. -/
theorem smoothDirichletGauss_expand (m : ℕ) [NeZero m] (a n : ZMod m) :
    ((m.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ m, smoothDirichletGauss m a χ * χ n) =
      if IsUnit n then ZMod.stdAddChar (a*n) else 0 := by
  classical
  have hm : (m.totient:ℂ)≠0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have hcalc :
      (∑ χ : DirichletCharacter ℂ m, smoothDirichletGauss m a χ * χ n) =
        ∑ b : (ZMod m)ˣ, ZMod.stdAddChar (a*(b:ZMod m)) *
          (if (b:ZMod m)=n then (m.totient:ℂ) else 0) := by
    unfold smoothDirichletGauss
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_assoc,← Finset.mul_sum]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit n]
  rw [hcalc]
  by_cases hn : IsUnit n
  · rw [ite_eq_left hn]
    let b := hn.unit
    have hb : (b:ZMod m)=n := hn.unit_spec
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left hb,hb]
      field_simp
    · intro c _ hc
      have hcn : (c:ZMod m)≠n := fun h => hc (Units.ext (h.trans hb.symm))
      rw [ite_eq_right hcn,mul_zero]
    · simp
  · rw [ite_eq_right hn]
    have hnot (b : (ZMod m)ˣ) : (b:ZMod m)≠n := fun h => hn (h ▸ b.isUnit)
    simp [hnot]

/-- The principal Gauss coefficient is the genuine unweighted unit sum. -/
theorem smoothDirichletGauss_principal (m : ℕ) [NeZero m] (a : ZMod m) :
    smoothDirichletGauss m a 1 = ∑ b : (ZMod m)ˣ, ZMod.stdAddChar (a*(b:ZMod m)) := by
  unfold smoothDirichletGauss
  apply Finset.sum_congr rfl
  intro b _
  rw [ZMod.inv_coe_unit,MulChar.one_apply_coe,mul_one]

/-- Character expansion for any finite weighted unit stratum. This
will be instantiated at the actual friable set and slow phase. -/
theorem smoothDirichletGauss_sum_weighted (m : ℕ) [NeZero m] (a : ZMod m)
    (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F.filter (fun n => n.Coprime m), ZMod.stdAddChar (a*(n:ZMod m))*w n) =
      (m.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ m, smoothDirichletGauss m a χ *
        (∑ n ∈ F, χ (n:ZMod m)*w n) := by
  classical
  rw [Finset.sum_filter,Finset.mul_sum]
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc (m.totient:ℂ)⁻¹]
  rw [← Finset.mul_sum,smoothDirichletGauss_expand]
  simp only [ZMod.isUnit_iff_coprime,ite_mul,zero_mul]

end
end Patience.Sharp
