module
public import Patience.ButsonMinorPointCharacterCentral

/-! # Central exceptional-prime deduction (Harper §3.3, p. 17)

The signed twisted prime-count upper estimate is isolated explicitly.
The weight, lower prime cutoff, modulus mask, and lost log-mass are
all exposed in the exact inequalities below.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology Chebyshev
noncomputable section

/-- Actual real part of the logarithmically weighted prime-character sum. -/
def smoothCharacterTheta {m : ℕ} (χ : DirichletCharacter ℂ m) (y : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, (χ (p:ZMod m)).re*log (p:ℝ)

private theorem character_dividing_prime_log_le {m : ℕ} (hm : 0<m) (y : ℝ) :
    (∑ p ∈ ((saddlePrimes y).filter fun p => p∣m),log (p:ℝ)) ≤ log (m:ℝ) := by
  have hSub : (saddlePrimes y).filter (fun p => p∣m)⊆m.primeFactors := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_saddlePrimes.mp h1).1,h2,hm.ne'⟩
  have hpos (p : ℕ) (hp : p∈m.primeFactors) : 0<(p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ ≤ ∑ p ∈ m.primeFactors,log (p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun p hp _ => log_nonneg
        (show (1:ℝ)≤p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ = log (∏ p ∈ m.primeFactors,(p:ℝ)) := (Real.log_prod (fun p hp => (hpos p hp).ne')).symm
    _ ≤ _ := log_le_log (Finset.prod_pos hpos) (by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

/-- The source positive truncated logarithmic prime difference after
charging both removed parts. No estimate for θχ is assumed here. -/
theorem smoothCharacterPrimeLogDifference_ge_theta {m : ℕ} (hm : 0<m)
    (χ : DirichletCharacter ℂ m) {y a : ℝ} (hy : 2≤y) (ha : 0<a) :
    y^(-a)*(θ y-smoothCharacterTheta χ y-2*√y*log y-2*log (m:ℝ)) ≤
      smoothCharacterPrimeLogDifference χ y a := by
  let P := saddlePrimes y
  let f (p : ℕ) := (1-(χ (p:ZMod m)).re)*log (p:ℝ)
  let G := P.filter (fun p => ¬p∣m ∧ √y≤(p:ℝ))
  let lo := P.filter (fun p : ℕ => (p:ℝ)<√y)
  let bad := P.filter (fun p => p∣m)
  have hF (p : ℕ) (hp : p∈P) : 0≤f p := by
    have hN : (χ (p:ZMod m)).re≤1 := (Complex.re_le_norm _).trans (χ.norm_le_one _)
    have h := log_nonneg (show (1:ℝ)≤p by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt.le)
    exact mul_nonneg (sub_nonneg.mpr hN) h
  have hF2 (p : ℕ) (hp : p∈P) : f p≤2*log (p:ℝ) := by
    have hN : |(χ (p:ZMod m)).re|≤1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hN).1])
      (log_nonneg (show (1:ℝ)≤p by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt.le))
  have hFull : ∑ p ∈ P,f p = θ y - smoothCharacterTheta χ y := by
    rw [saddle_theta_eq,smoothCharacterTheta,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold f
    ring
  have hlowCard : (lo.card:ℝ)≤√y := by
    refine (show (lo.card:ℝ)≤⌊√y⌋₊ by exact_mod_cast (show lo.card≤⌊√y⌋₊ by
      refine (Finset.card_le_card (s:=lo) (t:=Icc 1 ⌊√y⌋₊) ?_).trans_eq (by simp [Nat.card_Icc])
      intro p hp
      obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(mem_saddlePrimes.mp hp).1.pos,Nat.le_floor hlt.le⟩)).trans
      (Nat.floor_le (sqrt_nonneg _))
  have hlow : ∑ p ∈ lo,f p≤2*√y*log y := by
    have hl : 0≤log y := log_nonneg (by linarith)
    calc
      _ ≤ ∑ _p ∈ lo,2*log y := Finset.sum_le_sum (fun p hp => by
        have h := (Finset.mem_filter.mp hp).1
        obtain ⟨h1,h2⟩ := mem_saddlePrimes.mp h
        exact (hF2 p h).trans (mul_le_mul_of_nonneg_left
          (log_le_log (by exact_mod_cast h1.pos) h2) (by norm_num)))
      _ = (lo.card:ℝ)*(2*log y) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hlowCard (by positivity)).trans_eq (by ring)
  have hbad : ∑ p ∈ bad,f p≤2*log (m:ℝ) := by
    calc
      _ ≤ ∑ p ∈ bad,2*log (p:ℝ) := Finset.sum_le_sum (fun p hp => hF2 p (Finset.mem_filter.mp hp).1)
      _ = 2*∑ p ∈ bad,log (p:ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (character_dividing_prime_log_le hm y) (by norm_num)
  have hsplit : ∑ p ∈ P,f p ≤ (∑ p ∈ G,f p)+(∑ p ∈ lo,f p)+(∑ p ∈ bad,f p) := by
    unfold G lo bad
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun p hp => ?_)
    by_cases hd : p∣m <;> by_cases hl : (p:ℝ)<√y <;>
      simp [hd,hl,le_of_not_gt,not_le.mpr,hF p hp]
  have hG : θ y-smoothCharacterTheta χ y-2*√y*log y-2*log (m:ℝ) ≤ ∑ p ∈ G,f p := by
    rw [hFull] at hsplit
    linarith only [hsplit,hlow,hbad]
  have hWeight : y^(-a)*(∑ p ∈ G,f p)≤smoothCharacterPrimeLogDifference χ y a := by
    unfold smoothCharacterPrimeLogDifference G
    change y^(-a)*(∑ p ∈ P.filter (fun p => ¬p∣m ∧ √y≤(p:ℝ)),f p) ≤
      ∑ p ∈ P, if p∣m ∨ (p:ℝ)<√y then 0 else f p*(p:ℝ)^(-a)
    have hsum : (∑ p ∈ P, if p∣m ∨ (p:ℝ)<√y then 0 else f p*(p:ℝ)^(-a)) =
        ∑ p ∈ P.filter (fun p => ¬(p∣m ∨ (p:ℝ)<√y)),f p*(p:ℝ)^(-a) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp_all
    have he : P.filter (fun p => ¬(p∣m ∨ (p:ℝ)<√y)) =
      P.filter (fun p => ¬p∣m ∧ √y≤(p:ℝ)) := by
      ext p
      simp [not_lt]
    rw [hsum,he,Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_saddlePrimes.mp hp
    rw [mul_comm (y^(-a))]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
      (by exact_mod_cast h1.pos) h2 (by linarith)) (hF p hp)
  exact (mul_le_mul_of_nonneg_left hG (rpow_nonneg (by linarith) _)).trans hWeight

/-- Near t=0, the actual upper estimate for the twisted prime sum
is sufficient for arbitrary fixed power decay of the true Euler product.
This is the exact remaining exceptional arithmetic input: a one-sided
signed prime estimate, not a hypothesis on an entire smooth exponential sum. -/
theorem smoothCharacterEuler_order_two_restricted_central_of_theta {b B M : ℝ}
    (hb : b<1) (hB : 0≤B) (hM : 0≤M) :
    ∀ᶠ y : ℝ in atTop, ∀ (a t : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m),
      0<a → a≤b → 0<m → (m:ℝ)≤y^B → χ^2=1 →
      |2*t|≤(log y)⁻¹ → smoothCharacterTheta χ y≤(log 2/8)*y →
      ‖smoothCharacterEuler y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
        ‖smoothCharacterEuler y (1 : DirichletCharacter ℂ m) (a:ℂ)‖ * y^(-M) := by
  let C := log (2:ℝ)
  have hC : 0<C := log_pos (by norm_num)
  let K := C/(32*(B+1))
  have hK : 0<K := by unfold K; positivity
  have hKt : K*(32*(B+1))=C := by
    unfold K
    field_simp
  let D := C/(8*(M+1))
  have hD : 0<D := by unfold D; positivity
  have hDt : D*(8*(M+1))=C := by
    unfold D
    field_simp
  have hLog := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
    (c:=K) hK
  have hLog2 := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show 0<1-b by linarith)).bound
    (c:=D) hD
  filter_upwards [hLog,hLog2,saddleTheta_lower_eventually,eventually_ge_atTop (2:ℝ)] with
    y hLog hLog2 hone hy a t m χ ha hab hm hmy hχ ht hθ
  have hy₀ : 0<y := by linarith
  have hy₁ : 1<y := by linarith
  have hL : 0<log y := log_pos hy₁
  have hS : 1≤√y := Real.le_sqrt_of_sq_le (by linarith)
  have hLogm : log (m:ℝ)≤B*log y := by
    have hs := log_le_log (show (0:ℝ)<m by exact_mod_cast hm) hmy
    rwa [log_rpow hy₀] at hs
  have hLog' : log y≤K*√y := by
    simpa only [rpow_one,← sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg hL.le,
      abs_of_nonneg (sqrt_nonneg y)] using hLog
  have hLog2' : (log y)^2≤D*y^(1-b) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hL.le _),
      abs_of_nonneg (rpow_nonneg hy₀.le _)] at hLog2
    simpa only [rpow_two] using hLog2
  have hLoss : 2*√y*log y+2*log (m:ℝ)≤C*y/16 := by
    have h0 : B≤B*√y := le_mul_of_one_le_right hB hS
    calc
      _ ≤ 2*(B+1)*√y*log y := by
        nlinarith only [hLogm,mul_le_mul_of_nonneg_right h0 hL.le]
      _ ≤ 2*(B+1)*√y*(K*√y) := mul_le_mul_of_nonneg_left hLog' (by positivity)
      _ = C*y/16 := by
        have h := sq_sqrt hy₀.le
        calc
          _ = (K*(32*(B+1)))*(√y)^2/16 := by ring
          _ = _ := by rw [hKt,h]
  have hP : (C/4)*y^(1-a)≤smoothCharacterPrimeLogDifference χ y a := by
    have h0 : (C/4)*y≤θ y-smoothCharacterTheta χ y-2*√y*log y-2*log (m:ℝ) := by
      change C/2*y≤θ y at hone
      change smoothCharacterTheta χ y≤C/8*y at hθ
      linarith only [hLoss,hone,hθ,mul_nonneg hC.le hy₀.le]
    calc
      _ = y^(-a)*((C/4)*y) := by
        rw [rpow_sub hy₀,rpow_one,rpow_neg hy₀.le,div_eq_mul_inv]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h0 (rpow_nonneg hy₀.le _)).trans
        (smoothCharacterPrimeLogDifference_ge_theta hm χ hy ha)
  have hPower : 2*M*(log y)^2≤(C/4)*y^(1-a) := by
    have h1 : y^(1-b)≤y^(1-a) := rpow_le_rpow_of_exponent_le hy₁.le (by linarith)
    calc
      _ ≤ 2*(M+1)*(log y)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ 2*(M+1)*(D*y^(1-b)) := mul_le_mul_of_nonneg_left hLog2' (by positivity)
      _ = (C/4)*y^(1-b) := by
        calc
          _ = (D*(8*(M+1)))/4*y^(1-b) := by ring
          _ = _ := by rw [hDt]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hCentral := smoothCharacterDiscrepancy_central_ge_logDifference (a:=a) χ hχ hy₁ ht
  have hDamp : M*log y≤smoothCharacterDiscrepancy χ y a t := by
    have hh := (hPower.trans hP).trans hCentral
    exact (le_of_mul_le_mul_left (a := 2*log y) (by nlinarith only [hh]) (by positivity))
  apply (smoothCharacterEuler_norm_le_principal_mul_exp χ y ha t).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change exp (-smoothCharacterDiscrepancy χ y a t)≤y^(-M)
  rw [rpow_def_of_pos hy₀,exp_le_exp]
  nlinarith only [hDamp]

end
end Patience.Sharp
