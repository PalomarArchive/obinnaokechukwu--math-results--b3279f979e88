module
public import Patience.ButsonMajorHarperDensityBins
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! A bounded exponent in the published log-free zero-density input
is absorbed by the source geometric bins without losing the 0.9 saving.
The counting estimate itself is not asserted in this file. -/

@[expose] public section
namespace Patience.Sharp
open Real Finset
noncomputable section

theorem smoothHarperDensityBins_of_bounded_exponent {X Q ε a D : ℝ}
    (hX : 1<X) (hQ : 1≤Q) (hD : 0≤D) (hRoom : Q^D≤X^((1:ℝ)/20))
    (hε : 0<ε) (ha : 0<a) (hLog : a≤ε*log X)
    (S : Finset ℕ) (hS : ∀ k∈S, 1≤k) :
    ∑ k ∈ S, X^(-ε*(k:ℝ))*Q^(D*ε*((k:ℝ)+1)) ≤
      X^(-(9/10:ℝ)*ε)/(1-exp (-(9/10:ℝ)*a)) := by
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hX0 : 0≤X := zero_le_one.trans hX.le
  let Q' := Q^(D/3)
  have hQ' : 1≤Q' := one_le_rpow hQ (by positivity)
  have hQ'R : Q'≤X^((1:ℝ)/60) := by
    have h := rpow_le_rpow (rpow_nonneg hQ0 D) hRoom (show (0:ℝ)≤1/3 by norm_num)
    rwa [← rpow_mul hQ0,← rpow_mul hX0,
      show D*((1:ℝ)/3)=D/3 by ring,
      show (1:ℝ)/20*(1/3)=1/60 by norm_num] at h
  have h := smoothHarperDensityBins_geometric hX hQ' hQ'R hε ha hLog S hS
  convert h using 1
  apply sum_congr rfl
  intro k _
  dsimp only [Q']
  rw [← rpow_mul hQ0,show D/3*(3*ε*((k:ℝ)+1))=D*ε*((k:ℝ)+1) by ring]

/-- Harper case (ii) can use `X ≥ y^(1/100)`: the larger scale
exponent compensates exactly for that shortening. -/
theorem smoothHarperDensityBins_case_two {X y Q ε D : ℝ}
    (hX : 1<X) (hy : 1<y) (hQ : 1≤Q) (hD : 0≤D)
    (hScale : Q^(2000*D)≤y) (hWindow : y^((1:ℝ)/100)≤X)
    (hε : 0<ε) (hLog : 1≤ε*log y)
    (S : Finset ℕ) (hS : ∀ k∈S, 1≤k) :
    ∑ k ∈ S, X^(-ε*(k:ℝ))*Q^(D*ε*((k:ℝ)+1)) ≤
      X^(-(9/10:ℝ)*ε)/(1-exp (-(9/10:ℝ)*(1/100))) := by
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hy0 : 0<y := zero_lt_one.trans hy
  have hRoom : Q^D≤X^((1:ℝ)/20) := by
    have h1 := rpow_le_rpow (rpow_nonneg hQ0 _) hScale (show (0:ℝ)≤1/2000 by norm_num)
    rw [← rpow_mul hQ0,show (2000*D)*((1:ℝ)/2000)=D by ring] at h1
    have h2 := rpow_le_rpow (rpow_nonneg hy0.le _) hWindow (show (0:ℝ)≤1/20 by norm_num)
    rw [← rpow_mul hy0.le,show (1:ℝ)/100*(1/20)=1/2000 by norm_num] at h2
    exact h1.trans h2
  have hLog' := log_le_log (rpow_pos_of_pos hy0 _) hWindow
  rw [log_rpow hy0] at hLog'
  have h := mul_le_mul_of_nonneg_left hLog' hε.le
  exact smoothHarperDensityBins_of_bounded_exponent hX hQ hD hRoom hε
    (by norm_num : (0:ℝ)<1/100) (by nlinarith [hLog,h]) S hS

end
end Patience.Sharp
end
