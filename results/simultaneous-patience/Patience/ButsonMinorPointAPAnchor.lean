module
public import Patience.ButsonMinorPointAPScalar
public import Patience.ButsonMinorPointAPGcd

/-! # Harper §3 AP count with independent local comparison anchor

The fixed cutoff and global exponent depend on original N, but
Harper ultimately uses the true local right scale as comparison
anchor. The true count comparison is still an explicit premise. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- All finite and scalar parts of the published reduced-class
progression estimate at the actual fixed polylogarithmic saddle.
The remaining input compares actual Ψ counts, not a proposed model. -/
theorem minorSmoothProgression_polylog_at_anchor_of_scale {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (X a q K₀ : ℕ) (B Z A : ℝ), 0<K₀ → 0<q → a.Coprime q → 0≤A →
        (q:ℝ)*y≤Z → Z/((q:ℝ)*y)<B →
        (let T := Z/((q:ℝ)*y)
         ∀ j ∈ range (⌊log y/log 2⌋₊+1),
          ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ) ≤
            A*((friables K₀ y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(K₀:ℝ))^α) →
        ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
          (C*A)*((friables K₀ y).card:ℝ)*(Z/((q:ℝ)*(K₀:ℝ)))^α*log (N:ℝ) := by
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
  intro X a q K₀ B Z A hK₀ hq haq hA hZy hTB hscale
  classical
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let T := Z/((q:ℝ)*y)
  let J := ⌊log y/log 2⌋₊+1
  let G := ∑ j ∈ range J, ((2:ℝ)^j)^(α-1)
  let W := Z/((q:ℝ)*(K₀:ℝ))
  let K := (friables K₀ y).card
  have hy1 : 1<y := by linarith [hy.1]
  have hy0 : 0<y := by linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hN0 : (0:ℝ)<K₀ := by exact_mod_cast hK₀
  have hZ0 : 0<Z := (mul_pos hq0 hy0).trans_le hZy
  have hT0 : 0<T := by dsimp [T]; positivity
  have hs := minorHarmonic_dyadic_scale (T:=T) (B:=(K₀:ℝ)) (α:=α) (A:=A)
    hy1.le hT0 hN0 (by simpa only [Nat.floor_natCast] using hscale)
  have eT : T*y=Z/(q:ℝ) := by dsimp [T]; field_simp
  have hs' :
      (∑ m ∈ (friables ⌊Z/(q:ℝ)⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)), 1/(m:ℝ)) ≤
        (A*(K:ℝ)*((2*T/(K₀:ℝ))^α/T))*G := by simpa only [eT,Nat.floor_natCast] using hs
  have hfac : (2*Z/(q:ℝ))*((2*T/(K₀:ℝ))^α/T) =
      (2*(2:ℝ)^α)*(W^α)*y^(1-α) := by
    have e : 2*T/(K₀:ℝ)=2*(W/y) := by dsimp [T,W]; field_simp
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
    _ ≤ (2*Z/(q:ℝ))*((A*(K:ℝ)*((2*T/(K₀:ℝ))^α/T))*G) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = (A*(K:ℝ)*W^α)*((2*(2:ℝ)^α)*(y^(1-α)*G)) := by
      calc
        _ = (A*(K:ℝ))*((2*Z/(q:ℝ))*((2*T/(K₀:ℝ))^α/T))*G := by ring
        _ = _ := by rw [hfac]; ring
    _ ≤ (A*(K:ℝ)*W^α)*(4*(D*log (N:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [W]; positivity)
      exact mul_le_mul hc (hsc J) (by dsimp [G]; positivity) (by norm_num)
    _ = _ := by ring


/-- All residue classes, with only the actual dyadic smooth-count
comparison left as the named analytic input. -/
theorem minorSmoothProgression_polylog_all_at_anchor_of_scale {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (X a q K₀ : ℕ) (B Z A : ℝ), 0<K₀ → 0<q → 0≤A →
        (q:ℝ)*y≤Z → Z≤B →
        (let T := Z/((q:ℝ)*y)
         ∀ j ∈ range (⌊log y/log 2⌋₊+1),
          ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ) ≤
            A*((friables K₀ y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(K₀:ℝ))^α) →
        ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
          (C*A)*((friables K₀ y).card:ℝ)*(Z/((q:ℝ)*(K₀:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hred⟩ := minorSmoothProgression_polylog_at_anchor_of_scale hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hred,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)]
    with N hred hy hN
  dsimp only at hred ⊢
  intro X a q K₀ B Z A hK₀ hq hA hZy hZB hscale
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
    have heN : (Z/(d:ℝ))/(((q/d:ℕ):ℝ)*(K₀:ℝ))=Z/((q:ℝ)*(K₀:ℝ)) := by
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
    have h := hred (X/d) (a/d) (q/d) K₀ (B/(d:ℝ)) (Z/(d:ℝ)) A hK₀ hq' ha' hA hZy'
      hTB (by simpa only [heT] using hscale)
    simpa only [heN] using h
  · push Not at hs
    obtain ⟨p,hp,hpd,hpy⟩ := hs
    rw [minorSmoothProgression_eq_empty_of_prime hda hdq hp hpd hpy,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (log_nonneg hN0.le)


end
end Patience.Sharp
