module
public import Patience.ButsonMinorPointAPScalar

/-! # Harper Smooth Numbers Result 3 at the fixed cutoff: reduced class

Combines the proved interval and harmonic steps with the proved
fixed-polylog scalar bound. The actual count comparison from
de la Bretèche–Tenenbaum is kept as an explicit external premise,
applied only at the published dyadic endpoints. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- All finite and scalar parts of the published reduced-class
progression estimate at the actual fixed polylogarithmic saddle.
The remaining input compares actual Ψ counts, not a proposed model. -/
theorem minorSmoothProgression_polylog_of_scale {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (X a q : ℕ) (B Z A : ℝ), 0<q → a.Coprime q → 0≤A →
        (q:ℝ)*y≤Z → Z/((q:ℝ)*y)<B →
        (let T := Z/((q:ℝ)*y)
         ∀ j ∈ range (⌊log y/log 2⌋₊+1),
          ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ) ≤
            A*((friables N y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(N:ℝ))^α) →
        ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
          (C*A)*((friables N y).card:ℝ)*(Z/((q:ℝ)*(N:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hscalar⟩ := minorAPScalar_polylog hκ
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hκ2 : (2:ℝ)≤κ := by exact_mod_cast hκ
  have hb0 : 0<b := by
    dsimp [b]
    have h := (div_lt_one (by positivity : (0:ℝ)<2*κ)).2
      (show (1:ℝ)<2*κ by linarith)
    linarith
  have hb1 : b<1 := by
    have h : (0:ℝ)<1/(2*κ) := by positivity
    dsimp [b]; linarith
  have hb : 1-1/(κ:ℝ)<b := by
    have h := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  refine ⟨4*D,by positivity,?_⟩
  filter_upwards [hscalar,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ),
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb] with N hsc hy hN hαb
  dsimp only
  intro X a q B Z A hq haq hA hZy hTB hscale
  classical
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let T := Z/((q:ℝ)*y)
  let J := ⌊log y/log 2⌋₊+1
  let G := ∑ j ∈ range J, ((2:ℝ)^j)^(α-1)
  let W := Z/((q:ℝ)*(N:ℝ))
  let K := (friables N y).card
  have hy1 : 1<y := by linarith [hy.1]
  have hy0 : 0<y := by linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hZ0 : 0<Z := (mul_pos hq0 hy0).trans_le hZy
  have hT0 : 0<T := by dsimp [T]; positivity
  have hs := minorHarmonic_dyadic_scale (T:=T) (B:=(N:ℝ)) (α:=α) (A:=A)
    hy1.le hT0 hN0 (by simpa only [Nat.floor_natCast] using hscale)
  have eT : T*y=Z/(q:ℝ) := by dsimp [T]; field_simp
  have hs' :
      (∑ m ∈ (friables ⌊Z/(q:ℝ)⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)), 1/(m:ℝ)) ≤
        (A*(K:ℝ)*((2*T/(N:ℝ))^α/T))*G := by simpa only [eT,Nat.floor_natCast] using hs
  have hfac : (2*Z/(q:ℝ))*((2*T/(N:ℝ))^α/T) =
      (2*(2:ℝ)^α)*(W^α)*y^(1-α) := by
    have e : 2*T/(N:ℝ)=2*(W/y) := by dsimp [T,W]; field_simp
    rw [e,mul_rpow (by norm_num) (by dsimp [W]; positivity),div_rpow (by dsimp [W]; positivity) hy0.le,
      rpow_sub hy0,rpow_one]
    dsimp [T]
    field_simp
  have hc : 2*(2:ℝ)^α≤4 := by
    have ha1 : α≤1 := hαb.trans hb1.le
    have hr := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha1
    rw [rpow_one] at hr
    linarith
  change ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
    (4*D*A)*(K:ℝ)*W^α*log (N:ℝ)
  calc
    _ ≤ (2*Z/(q:ℝ))*(∑ m ∈ (friables ⌊Z/(q:ℝ)⌋₊ y).filter
        (fun m : ℕ => T<(m:ℝ)), 1/(m:ℝ)) :=
      minorSmoothProgression_card_le_harper X hq haq hy0 hZy hTB
    _ ≤ (2*Z/(q:ℝ))*((A*(K:ℝ)*((2*T/(N:ℝ))^α/T))*G) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = (A*(K:ℝ)*W^α)*((2*(2:ℝ)^α)*(y^(1-α)*G)) := by
      calc
        _ = (A*(K:ℝ))*((2*Z/(q:ℝ))*((2*T/(N:ℝ))^α/T))*G := by ring
        _ = _ := by rw [hfac]; ring
    _ ≤ (A*(K:ℝ)*W^α)*(4*(D*log (N:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [W]; positivity)
      exact mul_le_mul hc (hsc J) (by dsimp [G]; positivity) (by norm_num)
    _ = _ := by ring

end
end Patience.Sharp
