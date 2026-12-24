module
public import Patience.ButsonMinorMomentHarperLocalHarmonic
public import Patience.ButsonMinorMomentHarperHighRelative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual Harper Proposition 3 discrepancy bound per dyadic
row, at the frozen global cutoff, with both harmonic branches proved. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

theorem harperCutoff_eventually {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ X : ℕ in atTop, 3≤saddleCutoff κ X ∧
      saddleCutoff κ X≤(X:ℝ)^((1:ℝ)/100) := by
  have hpow : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    exact (tendsto_pow_atTop hκ.ne').comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo := hpow.eventually (eventually_ge_atTop (3:ℝ))
  have hlog := (isLittleO_log_rpow_rpow_atTop (κ:ℝ)
    (by norm_num : 0<(1:ℝ)/100)).bound (by norm_num : (0:ℝ)<1)
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog
  filter_upwards [hlo,hc,eventually_ge_atTop (1:ℕ)] with X hlow hlogX hX
  refine ⟨hlow,?_⟩
  have hx : (1:ℝ)≤X := by exact_mod_cast hX
  have hXnn : (0:ℝ)≤X := by positivity
  unfold saddleCutoff
  change ‖(Real.log (X:ℝ))^(κ:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/100)‖ at hlogX
  simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) κ),
    Real.norm_of_nonneg (Real.rpow_nonneg hXnn _),one_mul] using hlogX

/-- The full actual dyadic discrepancy count, with density error
δ+1/(J+1) and original height decay (q(1+|ηM|))^(-2/5). -/
theorem harperFriableRow_arc_upper_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ M q a J : ℕ,
        (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
        0<q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) → a.Coprime q →
        (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) → ∀ η δ : ℝ, 0≤δ →
        |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        (((momentFriableRow M y).filter (fun m : ℕ =>
          ‖(((m:ℝ)*((a:ℝ)/(q:ℝ)+η)):UnitAddCircle)‖≤δ)).card:ℝ) ≤
          C*((friables (2*M) y).card:ℝ)*
            (δ+1/((J:ℝ)+1)+(log (X:ℝ))^((9:ℝ)/2)*
              ((q:ℝ)*(1+|(M:ℝ)*η|))^(-(2:ℝ)/5)) := by
  obtain ⟨D,hD,hLow⟩ := harperLowerHarmonics_eventual hκ
  let A : ℝ := 57600*(1+4*π)
  let C : ℝ := 48*(1+A*(4/π)+D)
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLow,harperHighRelative_eventually hκ,harperFriableRow_arc_upper_smallOnly_eventual,
    harperCutoff_eventually (by omega : 0<κ),ht.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with X hLow hRel hRows hy hlog hX
  dsimp only
  intro M q a J hM hMX hq hqX ha hJ η δ hδ hη
  let y := saddleCutoff κ X
  let P : ℝ := (friables (2*M) y).card
  let V := (log (X:ℝ))^((9:ℝ)/2)*((q:ℝ)*(1+|(M:ℝ)*η|))^(-(2:ℝ)/5)
  let G := (∑ j∈Icc 1 J, 1/(π*(j:ℝ)))
  let U := (M:ℝ)/(X:ℝ)^((3:ℝ)/20)
  let I := 1/((J:ℝ)+1)
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hJX : J≤X := by
    exact_mod_cast hJ.trans ((rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (rpow_one _))
  have hg : G≤(2/π)*log (X:ℝ) := harperLocalHarmonic_log_le hJX hlog
  have hI : 0≤I := by dsimp [I]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  have hP : 0≤P := by dsimp [P]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  have hPi : 0<π := Real.pi_pos
  have hhigh : (A*U)*G≤(A*(4/π))*P*I := by
    calc
      _ ≤ (A*U)*((2/π)*log (X:ℝ)) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (A*(2/π))*(U*log (X:ℝ)) := by ring
      _ ≤ (A*(2/π))*(2*P/((J:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (hRel M J hM hMX hJ) (by positivity)
      _ = _ := by dsimp [I]; ring
  have hLow' := hLow M q a J hM hMX hq ha hJ η hη
  have hrow := hRows M q a J hM hMX hq hqX ha hJ y η δ hy.1 hy.2 hδ hη
  refine hrow.trans ?_
  have hXTerm : δ+1/(6*((J+1:ℕ):ℝ))≤δ+I := by
    apply add_le_add_right
    dsimp [I]
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  have hHigh' : ((57600*(1+4*π))*(M:ℝ)/(X:ℝ)^((3:ℝ)/20))*G ≤
      (A*(4/π))*P*I := by
    simpa only [A,U,mul_div_assoc] using hhigh
  have hLow'' : _ ≤ D*P*V := hLow'.trans_eq (by dsimp [V,P]; ring)
  calc
    _ ≤ 24*(2*(δ+I)*P+2*((A*(4/π))*P*I+D*P*V)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXTerm (by norm_num)) hP)
          (mul_le_mul_of_nonneg_left (add_le_add hHigh' hLow'') (by norm_num))) (by norm_num)
    _ ≤ C*P*(δ+I+V) := by
      dsimp [C]
      nlinarith only [mul_nonneg hP hδ,mul_nonneg hP hI,mul_nonneg hP hV,
        mul_nonneg (show 0≤A*(4/π)*P by positivity) hδ,
        mul_nonneg (show 0≤A*(4/π)*P by positivity) hV,
        mul_nonneg (show 0≤D*P by positivity) hδ,mul_nonneg (show 0≤D*P by positivity) hI]

end
end Patience.Sharp
