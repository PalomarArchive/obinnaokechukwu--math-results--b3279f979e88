module
public import Patience.ButsonMinorPointAPScaleTransfer
public import Patience.ButsonMinorPointAPGcd

/-! # Harper Smooth Numbers Result 3 at the fixed cutoff: all classes

Dividing the original progression by gcd(a,q) leaves T=Z/(qy) and
Z/q invariant. Thus the same original-scale count-comparison premise
suffices after the exact quotient, including nonreduced classes. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- All residue classes, with only the actual dyadic smooth-count
comparison left as the named analytic input. -/
theorem minorSmoothProgression_polylog_all_of_scale {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (X a q : ℕ) (B Z A : ℝ), 0<q → 0≤A →
        (q:ℝ)*y≤Z → Z≤B →
        (let T := Z/((q:ℝ)*y)
         ∀ j ∈ range (⌊log y/log 2⌋₊+1),
          ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ) ≤
            A*((friables N y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(N:ℝ))^α) →
        ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
          (C*A)*((friables N y).card:ℝ)*(Z/((q:ℝ)*(N:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hred⟩ := minorSmoothProgression_polylog_of_scale hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hred,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)]
    with N hred hy hN
  dsimp only at hred ⊢
  intro X a q B Z A hq hA hZy hZB hscale
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let d := a.gcd q
  have hd : 0<d := Nat.gcd_pos_of_pos_right a hq
  have hda : d∣a := Nat.gcd_dvd_left _ _
  have hdq : d∣q := Nat.gcd_dvd_right _ _
  have hy1 : 1<y := by linarith [hy.1]
  have hy0 : 0<y := zero_lt_one.trans hy1
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hZ0 : 0<Z := (mul_pos hq0 hy0).trans_le hZy
  have hN0 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  by_cases hs : ∀ p : ℕ, p.Prime → p∣d → (p:ℝ)≤y
  · have ⟨ha',he⟩ := minorSmoothProgression_card_gcd X (B:=B) (Z:=Z) hq hs
    change (minorSmoothProgression X y B Z a q).card =
      (minorSmoothProgression (X/d) y (B/(d:ℝ)) (Z/(d:ℝ)) (a/d) (q/d)).card at he
    rw [he]
    have hq' : 0<q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
    have hd0 : (0:ℝ)<d := by exact_mod_cast hd
    have hq'0 : (0:ℝ)<((q/d:ℕ):ℝ) := by exact_mod_cast hq'
    have hq'1 : (1:ℝ)≤((q/d:ℕ):ℝ) := by exact_mod_cast hq'
    have hdq' : ((q/d:ℕ):ℝ)*(d:ℝ)=q := by exact_mod_cast Nat.div_mul_cancel hdq
    have heZ : (Z/(d:ℝ))/((q/d:ℕ):ℝ)=Z/(q:ℝ) := by rw [div_div, mul_comm (d:ℝ), hdq']
    have heT : (Z/(d:ℝ))/(((q/d:ℕ):ℝ)*y)=Z/((q:ℝ)*y) := by
      rw [← div_div,heZ,div_div]
    have heN : (Z/(d:ℝ))/(((q/d:ℕ):ℝ)*(N:ℝ))=Z/((q:ℝ)*(N:ℝ)) := by
      rw [← div_div,heZ,div_div]
    have hZy' : ((q/d:ℕ):ℝ)*y≤Z/(d:ℝ) := by
      apply (le_div_iff₀ hd0).2
      calc
        _ = ((q/d:ℕ):ℝ)*(d:ℝ)*y := by ring
        _ ≤ Z := by rwa [hdq']
    have hTB : Z/(d:ℝ)/(((q/d:ℕ):ℝ)*y)<B/(d:ℝ) := by
      have hqy : (1:ℝ)<((q/d:ℕ):ℝ)*y := by
        nlinarith only [hy1,mul_le_mul_of_nonneg_right hq'1 hy0.le]
      apply (div_lt_iff₀ (mul_pos hq'0 hy0)).2
      exact (div_le_div_of_nonneg_right hZB hd0.le).trans_lt
        (lt_mul_of_one_lt_right (div_pos (hZ0.trans_le hZB) hd0) hqy)
    dsimp [y] at heT
    have h := hred (X/d) (a/d) (q/d) (B/(d:ℝ)) (Z/(d:ℝ)) A hq' ha' hA hZy'
      hTB (by simpa only [heT] using hscale)
    simpa only [heN] using h
  · push Not at hs
    obtain ⟨p,hp,hpd,hpy⟩ := hs
    rw [minorSmoothProgression_eq_empty_of_prime hda hdq hp hpd hpy,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (log_nonneg hN0.le)

end
end Patience.Sharp
