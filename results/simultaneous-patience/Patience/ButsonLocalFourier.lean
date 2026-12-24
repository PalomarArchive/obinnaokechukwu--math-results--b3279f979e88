module
public import Patience.ButsonLocalDensity
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Finite weighted orthogonality for the local factors

This is the character expansion at the start of the proof of the
published Lemma A.3, before partitioning frequencies by their exact conductor.
The modulus remains p^m; no limit or decay estimate is used. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The weighted character sum at one frequency modulo p^m. -/
def localSmoothWave (p m : ℕ) [NeZero (p^m)] (α y : ℝ) (r : ZMod (p^m)) : ℂ :=
  ∑ a : ZMod (p^m), (localSmoothWeight p m α y a : ℂ) * ZMod.stdAddChar (r*a)

private theorem weighted_frequency_expand {d : ℕ} [NeZero d]
    (w : ZMod d → ℂ) (N : ℕ) (r : ZMod d) :
    ZMod.stdAddChar (r * (-(N : ZMod d))) *
      (∑ a : ZMod d, w a * ZMod.stdAddChar (r*a))^3 =
      ∑ u ∈ (Finset.univ : Finset (ZMod d)) ×ˢ
        ((Finset.univ : Finset (ZMod d)) ×ˢ (Finset.univ : Finset (ZMod d))),
        (w u.1*w u.2.1*w u.2.2) * ZMod.stdAddChar (r*(u.1+u.2.1+u.2.2-(N : ZMod d))) := by
  simp only [pow_succ,pow_zero,one_mul,Finset.sum_product,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have harg : r*(a+b+c-(N:ZMod d))=r*(-(N:ZMod d))+r*a+r*b+r*c := by ring
  rw [harg]
  simp only [AddChar.map_add_eq_mul]
  ring

/-- The exact scaled local triple density is the complete cubic weighted
character sum. This is the first equality in the argument for Lemma A.3,
not the equality with a sum of smaller-conductor terms. -/
theorem localSmoothDensity_fourier (p m N : ℕ) (hp : p.Prime) (α y : ℝ) [NeZero (p^m)] :
    (localSmoothDensity p m N hp α y : ℂ) =
      ∑ r : ZMod (p^m), ZMod.stdAddChar (r * (-(N : ZMod (p^m)))) *
        (localSmoothWave p m α y r)^3 := by
  classical
  let d := p^m
  let w (x : ZMod d) := (localSmoothWeight p m α y x : ℂ)
  let S : Finset (ZMod d) := Finset.univ
  let P := S ×ˢ (S ×ˢ S)
  simp only [localSmoothWave,weighted_frequency_expand]
  rw [Finset.sum_comm]
  change _ = ∑ u ∈ P, ∑ r : ZMod d,
    (w u.1*w u.2.1*w u.2.2)*ZMod.stdAddChar (r*(u.1+u.2.1+u.2.2-(N : ZMod d)))
  simp only [← Finset.mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),
    ZMod.card,sub_eq_zero]
  unfold localSmoothDensity
  push_cast
  simp only [P, S, Finset.sum_product]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases h : a+b+c=(N:ZMod d)
  · simp only [ite_eq_left h, Complex.ofReal_mul]
    simp only [d,Nat.cast_pow,w]
    exact mul_comm _ _
  · simp only [ite_eq_right h, Complex.ofReal_zero, mul_zero]

end
end Patience.Sharp
