module
public import Patience.ButsonSmoothCount
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # An exact finite Fourier formula for the number of three friable summands
The modulus is chosen larger than all possible sums, so this counts the
integer equation, not just triples in the same congruence class. -/
@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- A single frequency of the unweighted positive friable set. -/
def friableWave {m : ℕ} [NeZero m] (N : ℕ) (y : ℝ) (r : ZMod m) : ℂ :=
  ∑ a ∈ friables N y, ZMod.stdAddChar (r * (a : ZMod m))

private theorem freq_expand {m : ℕ} [NeZero m] (S : Finset ℕ) (N : ℕ) (r : ZMod m) :
    ZMod.stdAddChar (r * (-(N : ZMod m))) * (∑ a ∈ S, ZMod.stdAddChar (r * (a : ZMod m)))^3 =
      ∑ u ∈ S ×ˢ (S ×ˢ S),
        ZMod.stdAddChar (r * (((u.1+u.2.1+u.2.2:ℕ) : ZMod m) - (N : ZMod m))) := by
  simp only [pow_succ, pow_zero, one_mul, Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [←AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

/-- Finite orthogonality gives an exact unweighted three-summand count
for every real smoothness threshold and every modulus above 3N.
No density estimate or lower bound on the number of solutions is used. -/
theorem smooth_triples_fourier {m N : ℕ} [NeZero m] (hm : 3*N<m) (y : ℝ) :
    (m:ℂ)*((smoothTriples N y).card:ℂ) =
      ∑ r : ZMod m, ZMod.stdAddChar (r * (-(N : ZMod m))) * (friableWave N y r)^3 := by
  classical
  let S := friables N y
  let P := S ×ˢ (S ×ˢ S)
  simp only [friableWave,freq_expand]
  rw [Finset.sum_comm]
  change _ = ∑ u ∈ P, ∑ r : ZMod m,
    ZMod.stdAddChar (r * (((u.1+u.2.1+u.2.2:ℕ) : ZMod m) - (N : ZMod m)))
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card, sub_eq_zero]
  have hb {a : ℕ} (ha : a∈S) : a≤N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have he (u : ℕ×ℕ×ℕ) (hu : u∈P) :
      (((u.1+u.2.1+u.2.2:ℕ):ZMod m)=(N:ZMod m)) ↔ u.1+u.2.1+u.2.2=N := by
    obtain ⟨ha,hb',hc⟩ := (show u.1∈S ∧ u.2.1∈S ∧ u.2.2∈S by
      simpa only [P, Finset.mem_product] using hu)
    have ha' := hb ha
    have hb'' := hb hb'
    have hc' := hb hc
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  calc
    _ = ∑ u ∈ P, if u.1+u.2.1+u.2.2=N then (m:ℂ) else 0 := by
      rw [← Finset.sum_filter]
      simp [smoothTriples,P,S,mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : u.1+u.2.1+u.2.2=N
      · simp only [ite_eq_left h, ite_eq_left ((he u hu).mpr h)]
      · simp only [ite_eq_right h, ite_eq_right ((he u hu).not.mpr h), Nat.cast_zero]

end
end Patience.Sharp
