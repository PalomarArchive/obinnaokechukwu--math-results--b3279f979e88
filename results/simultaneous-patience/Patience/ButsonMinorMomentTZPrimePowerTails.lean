module
public import Patience.ButsonMinorMomentTZMangoldtTails
public import Mathlib.NumberTheory.Chebyshev

/-! The composite contribution in Thorner–Zaman (4.7).
Only genuine prime powers contribute. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Complex
noncomputable section

private theorem source_tz_prime_power_geometric (p : ℕ) (hp : p.Prime)
    {η : ℝ} (hη : 0<η) (J : ℕ) :
    (∑ k∈Icc 1 J,
      if (p^k).Prime then 0 else ArithmeticFunction.vonMangoldt (p^k)*
        ((p^k:ℕ):ℝ)^(-(1/2+η))) ≤
      4*(ArithmeticFunction.vonMangoldt p*(p:ℝ)^(-(1+2*η))) := by
  let r := (p:ℝ)^(-(1/2+η))
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hp2 : 2≤(p:ℝ) := by exact_mod_cast hp.two_le
  have hr : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hrsq : r^2=(p:ℝ)^(-(1+2*η)) := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  have hr2 : r^2≤1/2 := by
    rw [hrsq]
    calc
      _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := by
        rw [Real.rpow_neg_one]
        simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hp2
  have hr3 : r≤3/4 := by nlinarith [sq_nonneg (r-3/4)]
  have hr1 : r<1 := by linarith
  have hsum : (∑ k∈Icc 2 J, r^k) ≤ 4*r^2 := by
    have h0 : Summable (fun k : ℕ => r^k) := summable_geometric_of_lt_one hr.le hr1
    have hh := (h0.mul_left (r^2)).sum_le_tsum (range (J-1)) (fun _ _ => by positivity)
    rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hr1] at hh
    have heq : (∑ k∈Icc 2 J, r^k) = ∑ k∈range (J-1), r^2*r^k := by
      apply sum_bij (i := fun k _ => k-2)
      · intro k hk
        simp only [mem_Icc] at hk
        rw [mem_range]
        omega
      · intro i hi j hj hij
        simp only [mem_Icc] at hi hj
        omega
      · intro k hk
        rw [mem_range] at hk
        exact ⟨k+2,mem_Icc.mpr (by omega),by omega⟩
      · intro k hk
        rw [← pow_add]
        simp only [mem_Icc] at hk
        congr 1
        omega
    rw [heq,mul_comm 4]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0≤r^2))
    rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr hr1)]
    linarith
  have hem : (Icc 1 J : Finset ℕ).filter (fun k => ¬(p^k).Prime) = Icc 2 J := by
    ext k
    simp only [mem_filter,mem_Icc]
    refine ⟨fun h => ⟨?_,h.1.2⟩,fun h => ⟨⟨by omega,h.2⟩,Nat.Prime.not_prime_pow (show 2≤k by omega)⟩⟩
    by_contra! hh
    have hk : k=1 := by omega
    simp [hk,hp] at h
  have hfilter : (∑ k∈Icc 1 J, if (p^k).Prime then 0 else
      ArithmeticFunction.vonMangoldt (p^k)*((p^k:ℕ):ℝ)^(-(1/2+η))) =
      ∑ k ∈ (Icc 1 J).filter (fun k => ¬(p^k).Prime),
      ArithmeticFunction.vonMangoldt (p^k)*((p^k:ℕ):ℝ)^(-(1/2+η)) := by
    rw [sum_filter]
    exact sum_congr rfl (fun k _ => by by_cases h : (p^k).Prime <;> simp [h])
  rw [hfilter,hem,← hrsq]
  have hel : ∀ k∈Icc 2 J, ArithmeticFunction.vonMangoldt (p^k)*
      ((p^k:ℕ):ℝ)^(-(1/2+η)) = ArithmeticFunction.vonMangoldt p*r^k := by
    intro k hk
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (mem_Icc.mp hk).1; omega),
      Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul hp0.le,
      mul_comm (k:ℝ),Real.rpow_mul hp0.le,Real.rpow_natCast]
  rw [sum_congr rfl hel,← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)

/-- Actual positive composite Dirichlet mass on a finite interval,
bounded by a fixed multiple of the ordinary prime mass at 1+2η. -/
theorem source_tz_composite_mangoldt_mass {η : ℝ} (hη : 0<η) (M : ℕ) :
    (∑ n∈Ioc 0 M, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n*
        (n:ℝ)^(-(1/2+η))) ≤ 4*smoothMangoldtMass (1+2*η) := by
  classical
  let F (n : ℕ) := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1/2+η))
  cases M with
  | zero =>
    simp only [Ioc_self,sum_empty]
    unfold smoothMangoldtMass
    positivity
  | succ M =>
    let W : ℕ := M+1
    let J := ⌊Real.log (W:ℝ)/Real.log 2⌋₊
    let P := (Ioc 0 W).filter Nat.Prime
    have hF (n : ℕ) : 0≤F n := by
      unfold F
      split <;> positivity
    have hFW (n : ℕ) (hn : ¬IsPrimePow n) : F n=0 := by
      simp [F,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
    change ∑ n∈Ioc 0 W,F n ≤ _
    have hfilt : (∑ n∈Ioc 0 W,F n) = ∑ n∈Ioc 0 W with IsPrimePow n,F n := by
      rw [sum_filter]
      exact sum_congr rfl (fun n _ => by by_cases h : IsPrimePow n <;> simp [h,hFW])
    rw [hfilt]
    have hsplit := Chebyshev.sum_PrimePow_eq_sum_sum F (show 0≤(W:ℝ) by positivity)
    rw [Nat.floor_natCast] at hsplit
    rw [hsplit]
    have hW1 : 1≤(W:ℝ) := by dsimp [W]; norm_cast; omega
    have hsub (k : ℕ) (hk : k∈Icc 1 J) :
        (Ioc 0 ⌊(W:ℝ)^((1:ℝ)/(k:ℝ))⌋₊).filter Nat.Prime⊆P := by
      intro p hp
      obtain ⟨hp0,hprime⟩ := mem_filter.mp hp
      have hk1 : (1:ℝ)≤k := by exact_mod_cast (mem_Icc.mp hk).1
      have hpow := Real.rpow_le_self_of_one_le hW1 (div_le_one (by linarith) |>.mpr hk1)
      apply mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp0).1,?_⟩,hprime⟩
      exact (mem_Ioc.mp hp0).2.trans (by simpa only [Nat.floor_natCast] using Nat.floor_le_floor hpow)
    have hS : Summable (fun p : ℕ => ArithmeticFunction.vonMangoldt p*(p:ℝ)^(-(1+2*η))) :=
      source_tz_mangoldt_positive_summable (by linarith)
    calc
      _ ≤ ∑ k∈Icc 1 J, ∑ p∈P,F (p^k) := sum_le_sum (fun k hk =>
        sum_le_sum_of_subset_of_nonneg (hsub k hk) (fun p _ _ => hF (p^k)))
      _ = ∑ p∈P, ∑ k∈Icc 1 J,F (p^k) := sum_comm
      _ ≤ ∑ p∈P, 4*(ArithmeticFunction.vonMangoldt p*(p:ℝ)^(-(1+2*η))) :=
        sum_le_sum (fun p hp => source_tz_prime_power_geometric p (mem_filter.mp hp).2 hη J)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hS.sum_le_tsum P (fun p _ => by positivity)) (by norm_num)


/-- Actual discarded composite terms are bounded at the same
negative exponential rate as the two external cutoffs. -/
theorem source_tz_weighted_composite_tail {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (hη : 0<η) (hη' : η≤1/256)
    (j M : ℕ) (V : Finset ℕ) (hV : V⊆Ioc 0 M) :
    η*‖∑ n∈V, if n.Prime then 0 else sourceTZWeightedTerm χ t η j n‖ ≤
      4*(Real.log 4+4)*(1/64:ℝ)^j := by
  classical
  let D : ℝ := (1/64:ℝ)^j
  let F (n : ℕ) := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1/2+η))
  have hF (n : ℕ) : 0≤F n := by
    unfold F
    split <;> positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hpt (n : ℕ) (hn : n∈V) :
      ‖if n.Prime then 0 else sourceTZWeightedTerm χ t η j n‖ ≤ D*F n := by
    by_cases hp : n.Prime
    · simp [F,hp]
    have hn0 : n≠0 := (mem_Ioc.mp (hV hn)).1.ne'
    have hn1 : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have ha : 0<(2*η)⁻¹ := by positivity
    have hu := mul_nonneg hη.le (Real.log_nonneg hn1)
    have ht := source_tz_poisson_exp_tilt j hu ha
    rw [inv_inv,show ((2*η)⁻¹-1)*(η*Real.log (n:ℝ))=-(η-1/2)*Real.log (n:ℝ) by
      have h0 := hη.ne'
      field_simp; ring] at ht
    have hh : sourceTZPoissonWeight j (η*Real.log (n:ℝ)) ≤
        Real.exp (-(η-1/2)*Real.log (n:ℝ))*D :=
      ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show 2*η≤(1/64:ℝ) by linarith) _) (by positivity))
    have hc := source_tz_weighted_exp_bound χ t η j n hη hn0 hD hh
    rw [show 1+(η-1/2)=1/2+η by ring] at hc
    simpa [F,hp] using hc
  have hM := source_tz_composite_mangoldt_mass hη M
  change (∑ n∈Ioc 0 M,F n) ≤ 4*smoothMangoldtMass (1+2*η) at hM
  have hDir := smoothMangoldtMass_le (show 1<1+2*η by linarith)
  rw [show 1+2*η-1=2*η by ring] at hDir
  calc
    _ ≤ η*(∑ n∈V,D*F n) := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (sum_le_sum hpt)) hη.le
    _ = η*(D*∑ n∈V,F n) := by simp_rw [mul_sum]
    _ ≤ η*(D*(4*smoothMangoldtMass (1+2*η))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hV (fun n _ _ => hF n)).trans hM) hD) hη.le
    _ ≤ η*(D*(4*((1+2*η)*(Real.log 4+4)/(2*η)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hDir (by norm_num)) hD) hη.le
    _ = D*(2*(1+2*η)*(Real.log 4+4)) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hD

end
end Patience.Sharp
end
