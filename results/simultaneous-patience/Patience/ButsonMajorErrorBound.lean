module
public import Patience.ButsonMajorDenominatorSums

/-! # The summable major-arc errors of Lemma 8.5 -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem smoothMajor_nat_coefficient_norm {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q a : ℕ) (α y : ℝ), 0<q → a.Coprime q →
      0<α → α≤1 →
      ‖smoothMajorNatCoefficient N q a α y‖ ≤ C^3*(q:ℝ)^(-3*α+3*ε) := by
  obtain ⟨C,hC,h⟩ := smoothModulusWave_primitive_norm_le_rpow he
  refine ⟨C,hC,?_⟩
  intro N q a α y hq hcop ha ha1
  let _ : NeZero q := ⟨hq.ne'⟩
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hu : IsUnit (a:ZMod q) := by simpa only [ZMod.isUnit_iff_coprime] using hcop
  have hcoef : smoothMajorNatCoefficient N q a α y =
      smoothMajorComplexCoefficient N q α y ((a:ℝ)/q) (a:ZMod q) := by
    rw [smoothMajorComplexCoefficient_eq_frequency]
    simp only [smoothMajorNatCoefficient,dite_eq_right hq.ne']
  rw [hcoef,smoothMajorComplexCoefficient,norm_mul]
  rw [show ‖smoothCircleChar (-(N:ℝ)*((a:ℝ)/q))‖=1 by
    simp [smoothCircleChar, Complex.norm_exp, Complex.mul_re, Complex.mul_im],one_mul,norm_pow]
  calc
    _ ≤ (C*(q:ℝ)^(-α+ε))^3 := pow_le_pow_left₀ (norm_nonneg _) (h q α y ha ha1 _ hu) _
    _ = _ := by
      rw [mul_pow, ← rpow_natCast ((q:ℝ)^(-α+ε)), ← rpow_mul hq₀.le]
      congr 1
      push_cast
      ring

private theorem arch_denominator_mul_rpow {Q q α ε : ℝ} (hQ : 0<Q) (hq : 0<q) :
    q^(-3*α+3*ε)*(Q/q)^(1-3*α) = Q^(1-3*α)*q^(-1+3*ε) := by
  rw [div_rpow hQ.le hq.le, div_eq_mul_inv, ← rpow_neg hq.le, ← mul_assoc,
    mul_comm (q^(-3*α+3*ε)) (Q^(1-3*α)),mul_assoc,← rpow_add hq]
  congr 1
  ring_nf

/-- The source per-center errors sum to (C/N (U + Q^{2-3α+3ε}))
with constants uniform on a compact α-range. -/
theorem smoothMajorPerCenterBound_sum {b ε : ℝ}
    (he : 0<ε) (hbe : 5+3*ε<6*b) (C K : ℝ)
    (hK : 0≤K) :
    ∃ M : ℝ, 0<M ∧ ∀ (N : ℕ) (Q α y U : ℝ), 0<N → 1≤Q →
      b≤α → α≤1 → 0≤U →
      (∑ i ∈ smoothMajorReducedCenters Q,
        smoothMajorPerCenterBound C K U Q α ε N i.1 (smoothMajorNatCoefficient N i.1 i.2 α y)) ≤
      M/(N:ℝ) * (U+Q^(2-3*α+3*ε)) := by
  let t₀ := -(3*(1-2*b+ε))
  have ht₀ : 2<t₀ := by dsimp [t₀]; linarith
  obtain ⟨A,hA,hAineq⟩ := smoothMajor_denominator_rpow_sum ht₀
  obtain ⟨B,hB,hBineq⟩ := smoothMajor_nat_coefficient_norm he
  let k₁ := 3*(C+K)^2*K*2
  let k₂ := B^3*2000
  let M := k₁*A + k₂ + 1
  have hk₁ : 0≤k₁ := by unfold k₁; positivity
  have hk₂ : 0≤k₂ := by unfold k₂; positivity
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro N Q α y U hN hQ hα hα₁ hU
  have hN₀ : (0:ℝ)<N := by exact_mod_cast hN
  have hQ₀ : 0<Q := zero_lt_one.trans_le hQ
  have ha : 0<α := by linarith
  let t := -(3*(1-2*α+ε))
  have htt : t₀≤t := by dsimp [t₀,t]; linarith
  have ht : 1≤t-1 := by linarith
  have hα' : 1≤3*α-1 := by linarith
  let s := smoothMajorReducedCenters Q
  let f (i : ℕ×ℕ) := (i.1:ℝ)^(-t)
  let g (i : ℕ×ℕ) := (i.1:ℝ)^(-1+3*ε)
  let v := Q^(1-3*α)
  have hv : 0≤v := rpow_nonneg hQ₀.le _
  have hpoint (i : ℕ×ℕ) (hi : i∈s) :
      smoothMajorPerCenterBound C K U Q α ε N i.1 (smoothMajorNatCoefficient N i.1 i.2 α y) ≤
      (k₁*U/(N:ℝ))*f i + (k₂*v/(N:ℝ))*g i := by
    obtain ⟨q,a⟩ := i
    obtain ⟨hq,_,_,hcop⟩ := (mem_smoothMajorReducedCenters hQ₀.le q a).mp hi
    have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
    unfold smoothMajorPerCenterBound
    apply add_le_add
    · change 3*(C+K)^2*K*U*(2*(q:ℝ)^(-t)/(N:ℝ)/(t-1)) ≤ _
      have htpos : 0<t-1 := zero_lt_one.trans_le ht
      have hn : 0≤2*(q:ℝ)^(-t)/(N:ℝ) := by positivity
      calc
        _ ≤ 3*(C+K)^2*K*U*(2*(q:ℝ)^(-t)/(N:ℝ)) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ htpos).mpr
            (le_mul_of_one_le_right hn ht)) (by positivity)
        _ = _ := by unfold k₁ f; ring
    · let z := (Q/(q:ℝ))^(1-3*α)
      have hz : 0≤z := by unfold z; positivity
      change ‖smoothMajorNatCoefficient N q a α y‖ * ((N:ℝ)⁻¹*(2000*z/(3*α-1))) ≤ _
      calc
        _ ≤ (B^3*(q:ℝ)^(-3*α+3*ε))*((N:ℝ)⁻¹*(2000*z)) :=
          mul_le_mul (hBineq N q a α y hq hcop ha hα₁)
            (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0<3*α-1)).mpr
              (le_mul_of_one_le_right (by positivity : 0≤2000*z) hα')) (by positivity))
            (by positivity) (by positivity)
        _ = (B^3*2000/(N:ℝ))*((q:ℝ)^(-3*α+3*ε)*z) := by ring
        _ = _ := by rw [show ((q:ℝ)^(-3*α+3*ε)*z) = v*g (q,a) by
                          exact arch_denominator_mul_rpow hQ₀ hq₀]
                    unfold k₂
                    ring
  have hvol : v*Q^(1+3*ε) = Q^(2-3*α+3*ε) := by
    unfold v
    rw [← rpow_add hQ₀]
    congr 1
    ring
  change (∑ i ∈ s, _) ≤ _
  calc
    _ ≤ ∑ i ∈ s, ((k₁*U/(N:ℝ))*f i+(k₂*v/(N:ℝ))*g i) := Finset.sum_le_sum hpoint
    _ = (k₁*U/(N:ℝ))*(∑ i ∈ s, f i)+(k₂*v/(N:ℝ))*(∑ i ∈ s, g i) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ (k₁*U/(N:ℝ))*A+(k₂*v/(N:ℝ))*Q^(1+3*ε) :=
      add_le_add (mul_le_mul_of_nonneg_left (hAineq Q t hQ₀.le htt) (by positivity))
        (mul_le_mul_of_nonneg_left (smoothMajor_arch_denominator_rpow_sum hQ he.le) (by positivity))
    _ = (k₁*A/(N:ℝ))*U + (k₂/(N:ℝ))*Q^(2-3*α+3*ε) := by rw [← hvol]; ring
    _ ≤ M/(N:ℝ)*(U+Q^(2-3*α+3*ε)) := by
      rw [mul_add]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp [M]; linarith)
          hN₀.le) hU
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by dsimp [M]; linarith [mul_nonneg hk₁ hA.le]) hN₀.le) (rpow_nonneg hQ₀.le _)

end
end Patience.Sharp
