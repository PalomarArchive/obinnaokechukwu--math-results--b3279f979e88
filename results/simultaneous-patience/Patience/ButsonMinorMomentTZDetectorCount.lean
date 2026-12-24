module
public import Patience.ButsonMinorMomentTZPrimeDetector
public import Patience.ButsonMinorMomentTZZeroCover

/-! Integrating the actual finite prime-prefix detector and counting
all near-one zeros with multiplicity, exactly as in TZ (4.9)–(4.10). -/

@[expose] public section
namespace Patience.Sharp
open Finset Set MeasureTheory Complex
open scoped MeasureTheory
noncomputable section

private theorem source_tz_interval_cauchy {a b : ℝ} (hab : a<b)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x^2) volume a b) :
    (∫ x in a..b,f x)^2 ≤ (b-a)*(∫ x in a..b,f x^2) := by
  let U : ℝ := ∫ x in a..b,f x
  let V : ℝ := ∫ x in a..b,f x^2
  let d := b-a
  let c := U/d
  have hd : 0<d := sub_pos.mpr hab
  let g (x : ℝ) := f x^2-(2*c)*f x+c^2
  have h := intervalIntegral.integral_nonneg (μ:=volume) hab.le (fun x _ => show 0≤g x by
    dsimp [g]
    nlinarith [sq_nonneg (f x-c)])
  change (0:ℝ)≤∫ x in a..b,g x at h
  rw [show g = fun x => (f x^2-(2*c)*f x)+c^2 from rfl,
    intervalIntegral.integral_add (hf2.sub (hf.const_mul (2*c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2 (hf.const_mul (2*c)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at h
  change 0≤V-(2*c)*U+d*c^2 at h
  have h' : V-(2*c)*U+d*c^2=(d*V-U^2)/d := by
    dsimp [c]
    field_simp
    ring
  rw [h'] at h
  change U^2≤d*V
  exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hd).mp h)

theorem source_tz_prime_prefix_sq_intervalIntegrable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a b : ℝ) (hab : a≤b) :
    IntervalIntegrable (fun x => ‖sourceTZPrimePrefix χ t a x‖^2) volume a b := by
  classical
  let T := (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime
  let C := ∑ p∈T, ‖sourceTZMangoldtTwist χ t p‖
  have hC : 0≤C := sum_nonneg (fun _ _ => norm_nonneg _)
  have hh := source_tz_prime_prefix_intervalIntegrable χ t a b hab
  have hN (x : ℝ) (hx : x≤b) : ‖sourceTZPrimePrefix χ t a x‖≤C := by
    unfold sourceTZPrimePrefix
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro p hp
    obtain ⟨hpB,hp'⟩ := Finset.mem_filter.mp hp
    have hhb : ⌊Real.exp x⌋₊≤⌊Real.exp b⌋₊ := Nat.floor_le_floor (Real.exp_le_exp.mpr hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hpB).1,
      (Finset.mem_Ioc.mp hpB).2.trans hhb⟩,hp'⟩
  have hII : AEStronglyMeasurable (sourceTZPrimePrefix χ t a) (volume.restrict (Set.Ioc a b)) :=
    hh.aestronglyMeasurable
  have hMeas : AEStronglyMeasurable (fun x => ‖sourceTZPrimePrefix χ t a x‖^2)
      (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    exact hII.norm.pow _
  refine (intervalIntegrable_const (a:=a) (b:=b) (μ:=volume) (c:=C^2)).mono_fun' hMeas ?_
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hN x (Set.mem_Ioc.mp hx).2) _

/-- Exact one-character near-one zero count in terms of the source
finite prime-window mean square. This is the deterministic bridge to
the genuine pre-sifted mean-value inequality, not a density premise. -/
theorem source_tz_zero_count_of_prime_mean_square :
    ∃ B C : ℝ, 1≤B ∧ 0<C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ Y δ L : ℝ, 1≤Y → 0<δ → δ≤1/512 →
      Real.log ((q:ℝ)*(Y+5))≤L →
      ∀ m : ℕ, 32*(B*(1+(2*δ)*L)+1)≤m →
      ∀ Z : Finset ℂ, (∀ ρ∈Z, 1-δ≤ρ.re ∧ |ρ.im|≤Y ∧ χ.LFunction ρ=0) →
      let η := 2*δ
      let a := sourceTZDetectorLo m η
      let b := sourceTZDetectorHi m η
      let E (t : ℝ) := ∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖^2
      IntervalIntegrable E volume (-(Y+1)) (Y+1) →
      η*(1/2:ℝ)^(6*m+4)*(∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ)) ≤
        C*(1+η*L)*η^4*(b-a)*(∫ t in (-(Y+1))..(Y+1), E t) := by
  obtain ⟨B,hB,hDet⟩ := source_tz_nearby_zero_prime_detector
  obtain ⟨C,hC,hCov⟩ := source_tz_window_overlap_count
  refine ⟨B,C,hB,hC,?_⟩
  intro q _ χ hχ Y δ L hY hδ hδ' hL m hm Z hZ
  let η : ℝ := 2*δ
  let a := sourceTZDetectorLo m η
  let b := sourceTZDetectorHi m η
  let A : ℝ := (1/2:ℝ)^(6*m+4)
  let E (t : ℝ) := ∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖^2
  let g (t : ℝ) := (η^4*(b-a))*E t
  change IntervalIntegrable E volume (-(Y+1)) (Y+1) → _

  intro hE
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : η≤1/256 := by dsimp [η]; linarith
  have hq0 : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hqY : (1:ℝ)≤q*(Y+5) := one_le_mul_of_one_le_of_one_le hq1 (by linarith)
  have hL0 : 0≤L := (Real.log_nonneg hqY).trans hL
  have hM : 0<(m:ℝ) := by dsimp [η] at *; nlinarith [mul_nonneg hη.le hL0]
  have hab : a<b := by
    dsimp [a,b,sourceTZDetectorLo,sourceTZDetectorHi]
    rw [div_lt_div_iff₀ (by positivity) hη]
    nlinarith [mul_pos hη hM]
  have hgn (t : ℝ) : 0≤g t := by
    dsimp [g,E]
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hLower (ρ : ℂ) (hρ : ρ∈Z) (t : ℝ) (ht : t∈Set.Icc (ρ.im-δ) (ρ.im+δ)) :
      A≤g t := by
    have hβ : ρ.re≤1 := by
      by_contra! hh
      have h0 := (hZ ρ hρ).2.2
      rw [χ.LFunction_eq_LSeries hh] at h0
      exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hh h0
    have hDisk := source_tz_detector_zero_in_disk hδ (hZ ρ hρ).1 hβ ht
    have htY : |t|≤Y+1 := by
      obtain ⟨hlo,hhi⟩ := abs_le.mp (hZ ρ hρ).2.1
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have htL : Real.log ((q:ℝ)*(|t|+4))≤L :=
      (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hq0.le)).trans hL
    have hPrime := hDet q χ hχ t η L hη hη' htL ⟨ρ,(hZ ρ hρ).2.2,hDisk⟩ m hm
    let R : ℝ := ∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖
    change (1/2:ℝ)^(3*m+2)≤η^2*R at hPrime
    have hCS := source_tz_interval_cauchy hab (fun x => ‖sourceTZPrimePrefix χ t a x‖)
      (source_tz_prime_prefix_intervalIntegrable χ t a b hab.le).norm
      (source_tz_prime_prefix_sq_intervalIntegrable χ t a b hab.le)
    change R^2≤(b-a)*E t at hCS
    have hh := pow_le_pow_left₀ (by positivity : 0≤(1/2:ℝ)^(3*m+2)) hPrime 2
    rw [← pow_mul,mul_pow,← pow_mul] at hh
    have hExp : (3*m+2)*2=6*m+4 := by omega
    rw [hExp,show (2:ℕ)*2=4 by norm_num] at hh
    exact hh.trans (by dsimp [g]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCS (by positivity))
  have hCov' := hCov q χ hχ Y δ L A hY hδ (by linarith) (by dsimp [A]; positivity) hL Z hZ g
    (hE.const_mul _) (fun t _ => hgn t) hLower
  change η*A*(∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ)) ≤
    C*(1+η*L)*(∫ t in (-(Y+1))..(Y+1), g t) at hCov'
  unfold g at hCov'
  rw [intervalIntegral.integral_const_mul] at hCov'
  exact hCov'.trans_eq (by ring)

end
end Patience.Sharp
end
