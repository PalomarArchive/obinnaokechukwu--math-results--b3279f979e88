module
public import Patience.ButsonMinorMomentDavenportBlocks

/-! Finite Fourier completion of the actual variable-length prefix
of each rational bilinear row. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Fourier coefficient of the actual integer prefix 0≤j<A in the
auxiliary Fourier modulus L. -/
def davenportPrefixCoeff {L : ℕ} [NeZero L] (A : ℕ) (r : ZMod L) : ℂ :=
  (L:ℂ)⁻¹ * ∑ j∈range A, ZMod.stdAddChar (r * (-(j:ZMod L)))

/-- The exact Fourier completion equals the genuine integer prefix,
not just a wraparound residue condition. -/
theorem davenportPrefixCoeff_indicator {L : ℕ} [NeZero L] {A h : ℕ}
    (hA : A≤L) (hh : h<L) :
    (∑ r : ZMod L, davenportPrefixCoeff A r * ZMod.stdAddChar (r*(h:ZMod L))) =
      if h<A then 1 else 0 := by
  have hL : (L:ℂ)≠0 := by exact_mod_cast NeZero.ne L
  simp only [davenportPrefixCoeff,mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  have hsum :
      (∑ r : ZMod L, ∑ j∈range A, ZMod.stdAddChar (r * (-(j:ZMod L))) *
          ZMod.stdAddChar (r*(h:ZMod L))) =
        if h<A then (L:ℂ) else 0 := by
    rw [Finset.sum_comm]
    have he (j : ℕ) (hj : j∈range A) :
        (∑ r : ZMod L, ZMod.stdAddChar (r * (-(j:ZMod L))) *
          ZMod.stdAddChar (r*(h:ZMod L))) = if j=h then (L:ℂ) else 0 := by
      simp_rw [←AddChar.map_add_eq_mul,←mul_add]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L),ZMod.card]
      have hx : (-(j:ZMod L))+(h:ZMod L)=0 ↔ j=h := by
        rw [neg_add_eq_sub,sub_eq_zero,ZMod.natCast_eq_natCast_iff',
          Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hA),eq_comm]
      simp only [hx,Nat.cast_ite,Nat.cast_zero]
    rw [Finset.sum_congr rfl he,Finset.sum_ite_eq' (range A) h]
    simp only [mem_range]
  rw [hsum]
  split <;> simp [hL]

/-- Exact Fourier completion of the prefix of a genuine rational
bilinear row. Each term on the right is the complete length-H
block wave with the original coefficients modulated by a unit phase. -/
theorem davenportPrefixWave_complete {q L : ℕ} [NeZero q] [NeZero L] (u : (ZMod q)ˣ)
    {A H : ℕ} (hA : A≤H) (hH : H≤L) (m : ℕ) (b : ℕ → ℂ) :
    davenportBlockWave u A b m =
      ∑ r : ZMod L, davenportPrefixCoeff A r *
        davenportBlockWave u H (fun h => b h * ZMod.stdAddChar (r*(h:ZMod L))) m := by
  simp only [davenportBlockWave,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (h : ℕ) (hh : h∈range H) :
      (∑ r : ZMod L, davenportPrefixCoeff A r *
        (b h * ZMod.stdAddChar (r*(h:ZMod L)) * ZMod.stdAddChar ((m:ZMod q)*u.val*(h:ZMod q)))) =
      if h<A then b h * ZMod.stdAddChar ((m:ZMod q)*u.val*(h:ZMod q)) else 0 := by
    calc
      _ = (b h * ZMod.stdAddChar ((m:ZMod q)*u.val*(h:ZMod q))) *
        ∑ r : ZMod L, davenportPrefixCoeff A r * ZMod.stdAddChar (r*(h:ZMod L)) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl (fun r _ => by ring)
      _ = _ := by
        rw [davenportPrefixCoeff_indicator (hA.trans hH) ((mem_range.mp hh).trans_le hH)]
        split <;> simp
  rw [Finset.sum_congr rfl he,←Finset.sum_filter]
  have hf : (range H).filter (fun h => h<A) = range A := by
    ext h
    simp only [mem_filter, mem_range]
    omega
  rw [hf]

end
end Patience.Sharp
