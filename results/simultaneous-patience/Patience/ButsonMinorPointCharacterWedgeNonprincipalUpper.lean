module
public import Patience.ButsonMinorMomentDirichletRemainder
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # Near-zero extraction from the actual nonprincipal MV 11.1 sum

Only specified actual nearby zeros are kept, with unit weight. The
discarded zeros have nonnegative real part in the original sum.
-/

@[expose] public section
namespace Patience.Sharp
open Complex Real Filter Finset Metric Set
noncomputable section

/-- Any distinct selected actual nearby zeros contribute their genuine
inverse terms to the one-sided bound. The source multiplicity is≥1. -/
theorem smoothCharacterWedge_nonprincipal_logDeriv_upper :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ≠1)
      (σ t : ℝ), 1<σ → σ≤2 →
      ∀ (A : Finset ℂ), (∀ w∈A, ‖w‖≤5/6 ∧ χ.LFunction (w+((3/2:ℂ)+(t:ℂ)*I))=0) →
      (-(logDeriv χ.LFunction ((σ:ℂ)+(t:ℂ)*I))).re ≤
        C*Real.log ((q:ℝ)*(|t|+4))-
          ∑ w∈A,((((σ:ℂ)+(t:ℂ)*I)-(w+((3/2:ℂ)+(t:ℂ)*I)))⁻¹).re := by
  classical
  obtain ⟨C,hC,H⟩ := source_nonprincipal_logDeriv_remainder
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ σ t hσ hσ' A hA
  let c := (3/2:ℂ)+(t:ℂ)*I
  let f := fun w : ℂ => χ.LFunction (w+c)
  let U := closedBall (0:ℂ) (5/6)
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))
  let S := hFin.toFinset
  let s := (σ:ℂ)+(t:ℂ)*I
  let E := C*Real.log ((q:ℝ)*(|t|+4))
  let W (w : ℂ) := ((s-(w+c))⁻¹).re
  have hRe : 1<s.re := by simpa [s] using hσ
  obtain ⟨hS,hm,hR⟩ := H q χ hχ σ t (by linarith) hσ'
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hRe.le)
  change (∀ w, w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0) at hS
  change (∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ)) at hm
  change ‖logDeriv χ.LFunction s - ∑ w∈S,(d w:ℂ)*(s-(w+c))⁻¹‖≤E at hR
  have hSub : A ⊆ S := fun w hw => (hS w).mpr (hA w hw)
  have hW (w : ℂ) (hw : w∈S) : 0≤W w := by
    have hle : (w+c).re≤1 := by
      by_contra hn
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (lt_of_not_ge hn).le
        ((hS w).mp hw).2
    unfold W
    rw [Complex.inv_re,Complex.sub_re]
    exact div_nonneg (sub_nonneg.mpr (hle.trans hRe.le)) (Complex.normSq_nonneg _)
  have hd (w : ℂ) (hw : w∈S) : (1:ℝ)≤(d w:ℝ) := by
    have hn := hFin.mem_toFinset.mp hw
    have hp : 0<analyticOrderNatAt χ.LFunction (w+c) := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply hn
      rw [hm w hw,hz,Int.ofNat_zero]
    rw [hm w hw,Int.cast_natCast]
    exact_mod_cast hp
  have hsum : (∑ w∈A,W w)≤(∑ w∈S,(d w:ℂ)*(s-(w+c))⁻¹).re := by
    rw [Complex.re_sum]
    have hEq : ∀ w, ((d w:ℂ)*(s-(w+c))⁻¹).re=(d w:ℝ)*W w := by
      intro w
      simp [Complex.mul_re,W]
    simp only [hEq]
    calc
      _ ≤ ∑ w∈A,(d w:ℝ)*W w := sum_le_sum fun w hw =>
        le_mul_of_one_le_left (hW w (hSub hw)) (hd w (hSub hw))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun w hw _ =>
        mul_nonneg (zero_le_one.trans (hd w hw)) (hW w hw))
  have hLower := (neg_le_neg hR).trans (show -‖_‖ ≤ (_:ℂ).re from (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _))
  rw [Complex.sub_re] at hLower
  rw [Complex.neg_re]
  change -(logDeriv χ.LFunction s).re≤E-∑ w∈A,W w
  linarith

end
end Patience.Sharp
