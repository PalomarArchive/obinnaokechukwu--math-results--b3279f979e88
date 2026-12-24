module
public import Patience.ButsonMinorMomentTZPrimePowerTails
public import Patience.ButsonMinorMomentTZPrimeAbel
public import Patience.ButsonMinorMomentTZPoissonDeriv
public import Patience.ButsonMinorMomentTZZeroDetection

/-! The finite prime-prefix detector in Thorner–Zaman §4.2–4.3,
using exact log cutoffs and weakened absolute constants. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset MeasureTheory
open scoped MeasureTheory
noncomputable section

def sourceTZDetectorLo (m : ℕ) (η : ℝ) : ℝ := (m:ℝ)/(256*η)
def sourceTZDetectorHi (m : ℕ) (η : ℝ) : ℝ := 64*(m:ℝ)/η

private theorem source_tz_detector_cutoffs {m : ℕ} {η : ℝ} (hη : 0<η) :
    0≤sourceTZDetectorLo m η ∧ sourceTZDetectorLo m η≤sourceTZDetectorHi m η := by
  constructor
  · unfold sourceTZDetectorLo
    positivity
  · unfold sourceTZDetectorLo sourceTZDetectorHi
    rw [div_le_div_iff₀ (by positivity) hη]
    nlinarith [mul_nonneg hη.le (show (0:ℝ)≤m by positivity)]

private theorem source_tz_prime_abel_integral_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a b η : ℝ) (ha : 0≤a) (hab : a≤b)
    (hη : 0≤η) (j : ℕ) :
    let F (x : ℝ) := sourceTZPoissonWeight (j+1) (η*x)
    ‖∑ p∈(Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime,
      (F (Real.log (p:ℝ)):ℂ)*sourceTZMangoldtTwist χ t p‖ ≤
      F b*‖sourceTZPrimePrefix χ t a b‖ +
        η*(∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖) := by
  let F (x : ℝ) := sourceTZPoissonWeight (j+1) (η*x)
  let G (x : ℝ) := η*(sourceTZPoissonWeight j (η*x)-sourceTZPoissonWeight (j+1) (η*x))
  let S := sourceTZPrimePrefix χ t a
  have hG : Continuous G := by
    unfold G
    exact continuous_const.mul
      (((source_tz_poisson_continuous j).comp (continuous_const.mul continuous_id)).sub
        ((source_tz_poisson_continuous (j+1)).comp (continuous_const.mul continuous_id)))
  have hSI := source_tz_prime_prefix_intervalIntegrable χ t a b hab
  have hGI : IntervalIntegrable (fun x => (G x:ℂ)*S x) volume a b := by
    have hh := hSI.mul_continuousOn ((Complex.continuous_ofReal.comp hG).continuousOn)
    rw [show (fun x => (G x:ℂ)*S x) = (fun x => S x*(Complex.ofReal ∘ G) x) from
      funext (fun x => mul_comm _ _)]
    exact hh
  have hI : ‖∫ x in a..b, (G x:ℂ)*S x‖ ≤ η*∫ x in a..b, ‖S x‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hGI.norm (hSI.norm.const_mul η)
    intro x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (source_tz_poisson_deriv_scale_bound j hη (ha.trans hx.1)) (norm_nonneg _)
  change ‖∑ p∈(Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime,
    (F (Real.log (p:ℝ)):ℂ)*sourceTZMangoldtTwist χ t p‖ ≤ _
  rw [source_tz_prime_abel χ t a b hab F G (source_tz_poisson_hasDerivAt_scale j η) hG]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (source_tz_poisson_nonneg _ (by
    exact mul_nonneg hη (ha.trans hab)))]
  exact add_le_add_right hI _

private theorem source_tz_prime_endpoint {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (hη : 0<η) (hη' : η≤1)
    {m j : ℕ} (hj : j≤2*m) (a : ℝ) :
    let b := sourceTZDetectorHi m η
    η*(sourceTZPoissonWeight j (η*b)*‖sourceTZPrimePrefix χ t a b‖) ≤
      3*(Real.log 4+4)*(1/64:ℝ)^j := by
  classical
  let b := sourceTZDetectorHi m η
  let T := (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime
  let f := sourceTZMangoldtTwist χ t
  let w := sourceTZPoissonWeight j (η*b)
  let D : ℝ := (1/64:ℝ)^j
  let A (p : ℕ) := ArithmeticFunction.vonMangoldt p*(p:ℝ)^(-(1+η/2))
  have hb : 0≤b := by dsimp [b,sourceTZDetectorHi]; positivity
  have hwb : 0≤w := source_tz_poisson_nonneg j (mul_nonneg hη.le hb)
  have hbE : η*b=64*(m:ℝ) := by dsimp [b,sourceTZDetectorHi]; field_simp
  have hw : w≤Real.exp (-(η*b/2))*D :=
    source_tz_poisson_large j (by positivity) (by
      rw [hbE]
      have hh : (j:ℝ)≤2*(m:ℝ) := by exact_mod_cast hj
      linarith)
  have hpt (p : ℕ) (hp : p∈T) : w*‖f p‖ ≤ D*A p := by
    obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hp
    have hp0 : 0<(p:ℝ) := by exact_mod_cast hp'.pos
    have hpB : Real.log (p:ℝ)≤b := (Real.log_le_iff_le_exp hp0).mpr
      ((Nat.le_floor_iff (Real.exp_pos b).le).mp (Finset.mem_Ioc.mp hmem).2)
    have hExp : Real.exp (-(η*b/2))≤(p:ℝ)^(-(η/2)) := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hpB)]
    refine (mul_le_mul (hw.trans (mul_le_mul_of_nonneg_right hExp (by dsimp [D]; positivity)))
      (source_tz_twist_norm_le χ t p) (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [A]
    rw [show -(1+η/2)=(-(η/2))+(-1) by ring,Real.rpow_add hp0,Real.rpow_neg_one,
      div_eq_mul_inv]
    ring
  have hS : Summable A := source_tz_mangoldt_positive_summable (by linarith)
  have hMass := smoothMangoldtMass_le (a:=1+η/2) (by linarith)
  rw [show 1+η/2-1=η/2 by ring] at hMass
  change (∑' p,A p)≤_ at hMass
  change η*(w*‖∑ p∈T,f p‖)≤_
  calc
    _ ≤ η*(w*(∑ p∈T,‖f p‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hwb) hη.le
    _ = η*(∑ p∈T,w*‖f p‖) := by rw [mul_sum]
    _ ≤ η*(∑ p∈T,D*A p) := mul_le_mul_of_nonneg_left (sum_le_sum hpt) hη.le
    _ ≤ η*(D*((1+η/2)*(Real.log 4+4)/(η/2))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hS.sum_le_tsum _ (fun p _ => by dsimp [A]; positivity)).trans hMass) (by dsimp [D]; positivity)) hη.le
    _ = D*((2+η)*(Real.log 4+4)) := by field_simp
    _ ≤ _ := by
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by dsimp [D]; positivity)

/-- The precise upper bound by the finite prime prefix and three
discarded small contributions, with the honest weaker constants. -/
theorem source_tz_scaled_derivative_prime_upper {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (hη : 0<η) (hη' : η≤1/256)
    {m k : ℕ} (hm : 1≤m) (hk : m+1≤k) (hk' : k≤m+m/32) :
    let a := sourceTZDetectorLo m η
    let b := sourceTZDetectorHi m η
    ‖sourceTZScaledDerivative χ t η k‖ ≤
      η^2*(∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖)+
      12*(Real.log 4+4)*(1/64:ℝ)^(k-1) := by
  classical
  let a := sourceTZDetectorLo m η
  let b := sourceTZDetectorHi m η
  let V := Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊
  let j := k-1
  let W := sourceTZWeightedTerm χ t η j
  let Out (n : ℕ) := if n∈V then 0 else W n
  let F (x : ℝ) := sourceTZPoissonWeight j (η*x)
  let D : ℝ := (1/64:ℝ)^j
  let K := Real.log 4+4
  have hj : m≤j := by dsimp [j]; omega
  have hj' : j≤2*m := by dsimp [j]; have := Nat.div_le_self m 32; omega
  have hη1 : η≤1 := by linarith
  obtain ⟨ha,hab⟩ := source_tz_detector_cutoffs (m:=m) hη
  have hd := source_tz_scaled_mangoldt_series χ t η hη (by omega : 1≤k)
  change sourceTZScaledDerivative χ t η k = -(η:ℂ)*(∑' n,W n) at hd
  have hs := source_tz_weighted_mangoldt_summable χ t η j hη
  have hsplit : (∑' n,W n) = (∑ n∈V,W n)+(∑' n, Out n) := by
    rw [← hs.sum_add_tsum_compl (s:=V),_root_.tsum_subtype]
    congr 2
    ext n
    by_cases hn : n∈V <;> simp [Out,W,hn,Set.indicator]
  have hOut := source_tz_mangoldt_outside_window χ t η hη hη1 hj hj' V (by
    intro n hn
    by_cases hn0 : n=0
    · left; simp [hn0]
    have hnpos : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    by_cases hnL : n≤⌊Real.exp a⌋₊
    · left
      have ha' := (Real.log_le_iff_le_exp hnpos).mpr ((Nat.le_floor_iff (Real.exp_pos a).le).mp hnL)
      rw [show (m:ℝ)=256*η*a by dsimp [a,sourceTZDetectorLo]; field_simp]
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr ha')]
    · right
      have hnH : ⌊Real.exp b⌋₊<n := by
        by_contra! h
        exact hn (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hnL,h⟩)
      have hb' := (Real.lt_log_iff_exp_lt hnpos).mpr ((Nat.floor_lt (Real.exp_pos b).le).mp hnH)
      rw [show 64*(m:ℝ)=η*b by dsimp [b,sourceTZDetectorHi]; field_simp]
      exact mul_le_mul_of_nonneg_left hb'.le hη.le)
  have hV0 : V⊆Finset.Ioc 0 ⌊Real.exp b⌋₊ := by
    intro n hn
    obtain ⟨hh,hb'⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hh,hb'⟩
  have hComp := source_tz_weighted_composite_tail χ t η hη hη' j _ V hV0
  have hW : (∑ n∈V,W n) = (∑ n∈V.filter Nat.Prime,W n)+
      ∑ n∈V, if n.Prime then 0 else W n := by
    rw [sum_filter,← sum_add_distrib]
    exact sum_congr rfl (fun n _ => by by_cases hn : n.Prime <;> simp [hn])
  have hj0 : 1≤j := hm.trans hj
  have hPrime := source_tz_prime_abel_integral_norm χ t a b η ha hab hη.le (j-1)
  dsimp only at hPrime
  rw [Nat.sub_add_cancel hj0] at hPrime
  change ‖∑ n∈V.filter Nat.Prime,W n‖≤F b*‖sourceTZPrimePrefix χ t a b‖+
    η*(∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖) at hPrime
  have hEnd := source_tz_prime_endpoint χ t η hη hη1 hj' a
  change η*(F b*‖sourceTZPrimePrefix χ t a b‖)≤3*K*D at hEnd
  change η*‖∑' n,Out n‖≤5*K*D at hOut
  change η*‖∑ n∈V,if n.Prime then 0 else W n‖≤4*K*D at hComp
  change _ ≤ η^2*(∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖)+12*K*D
  rw [hd,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hη.le,hsplit,hW]
  calc
    _ ≤ η*(‖∑ n∈V.filter Nat.Prime,W n‖+
        ‖∑ n∈V, if n.Prime then 0 else W n‖ + ‖∑' n,Out n‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) hη.le
    _ ≤ _ := by
      rw [mul_add,mul_add]
      have hh := mul_le_mul_of_nonneg_left hPrime hη.le
      rw [mul_add] at hh
      nlinarith [hComp,hEnd,hOut]


/-- Thorner–Zaman's finite-prime detection conclusion with absolute
nonoptimized constants, and the original genuine nearby-zero premise.
The common log-height L and arbitrary enlarged derivative order m allow
the lower cutoff to satisfy any fixed power threshold in the sieve. -/
theorem source_tz_nearby_zero_prime_detector :
    ∃ B : ℝ, 1≤B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η L : ℝ, 0<η → η≤1/256 → Real.log ((q:ℝ)*(|t|+4))≤L →
      (∃ ρ : ℂ, χ.LFunction ρ=0 ∧ ‖ρ-((1:ℂ)+(t:ℂ)*I)‖≤η) →
      ∀ m : ℕ, 32*(B*(1+η*L)+1)≤m →
      let a := sourceTZDetectorLo m η
      let b := sourceTZDetectorHi m η
      (1/2:ℝ)^(3*m+2)≤η^2*(∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖) := by
  obtain ⟨B₀,hB₀,hDet⟩ := source_tz_nearby_zero_detected
  let R : ℝ := 12*(Real.log 4+4)
  let B := max B₀ R
  have hB : 1≤B := hB₀.trans (le_max_left _ _)
  have hR : 0≤R := by dsimp [R]; positivity
  refine ⟨B,hB,?_⟩
  intro q _ χ hχ t η L hη hη' hL hzero m hm
  have hQ : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hL0 : 0≤L := le_trans (Real.log_nonneg (by
    nlinarith [abs_nonneg t,mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg t)])) hL
  have hU : (1:ℝ)≤1+η*L := by nlinarith
  have hBB : B₀≤B := le_max_left _ _
  have hprod := mul_le_mul_of_nonneg_right hBB (show 0≤1+η*L by linarith)
  have hB' : 32*(B₀*(1+η*L)+1)≤m := by linarith
  obtain ⟨k,hk,hk',hDer⟩ := hDet q χ hχ t η L hη hη' hL hzero m hB'
  have hmR : R≤(m:ℝ) := by
    have hh := (le_max_right B₀ R).trans (le_mul_of_one_le_right (zero_le_one.trans hB) hU)
    nlinarith
  have hm1 : 1≤m := by
    have hh := le_mul_of_one_le_right (zero_le_one.trans hB) hU
    exact_mod_cast (show (1:ℝ)≤m by linarith [hB.trans hh])
  have hUp := source_tz_scaled_derivative_prime_upper χ t η hη hη' hm1 hk hk'
  let E := η^2*(∫ x in sourceTZDetectorLo m η..sourceTZDetectorHi m η,
      ‖sourceTZPrimePrefix χ t (sourceTZDetectorLo m η) x‖)
  change ‖sourceTZScaledDerivative χ t η k‖≤E+R*(1/64:ℝ)^(k-1) at hUp
  have hm2 : (m:ℝ)≤(2:ℝ)^m := by exact_mod_cast m.lt_two_pow_self.le
  have hErr : R*(1/64:ℝ)^(k-1)≤(1/2:ℝ)^(3*m+2) := by
    calc
      _ ≤ (2:ℝ)^m*(1/64:ℝ)^m := mul_le_mul (hmR.trans hm2)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = (1/2:ℝ)^(5*m) := by
        rw [← mul_pow,show (2:ℝ)*(1/64:ℝ)=(1/2:ℝ)^5 by norm_num,← pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hMain := hDer.trans hUp
  change (1/2:ℝ)^(3*m+2)≤E
  rw [show 3*m+2=(3*m+1)+1 by omega,pow_succ] at hErr ⊢
  linarith

end
end Patience.Sharp
end
