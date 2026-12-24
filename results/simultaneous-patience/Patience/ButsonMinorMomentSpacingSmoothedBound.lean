module
public import Patience.ButsonMinorMomentSpacingBessel
public import Patience.ButsonMinorMomentSpacingWeighted
public import Patience.ButsonMinorMomentSpacingDifferences

/-! Bourgain's three-term bound for the actual Fejér-smoothed
rational spacing kernel. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real MeasureTheory
noncomputable section

private theorem phase_energy_even (T : Finset UnitAddCircle) (n : ℤ) :
    ‖momentPhaseFourier T (-n)‖ = ‖momentPhaseFourier T n‖ := by
  have he : momentPhaseFourier T (-n) = (starRingEnd ℂ) (momentPhaseFourier T n) := by
    simp [momentPhaseFourier, map_sum]
  rw [he,Complex.norm_conj]

private theorem phase_energy_natAbs (T : Finset UnitAddCircle) (n : ℤ) :
    ‖momentPhaseFourier T n‖ = ‖momentPhaseFourier T (-(n.natAbs:ℤ))‖ := by
  cases n with
  | ofNat j =>
    exact (phase_energy_even T (j:ℤ)).symm
  | negSucc j =>
    have h : Int.negSucc j = -(↑((Int.negSucc j).natAbs):ℤ) := by omega
    exact congrArg (fun a => ‖momentPhaseFourier T a‖) h

private theorem phase_energy_bound (T : Finset UnitAddCircle) (n : ℤ) :
    ‖momentPhaseFourier T n‖≤(T.card:ℝ) := by
  unfold momentPhaseFourier
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [AddCircle.fourier_apply,Circle.norm_coe,sum_const,nsmul_eq_mul,mul_one]

private theorem phase_energy_zero (T : Finset UnitAddCircle) :
    ‖momentPhaseFourier T 0‖=(T.card:ℝ) := by
  simp [momentPhaseFourier]

private theorem momentDivisors_card_zero (Q : ℕ) : (momentDivisors Q 0).card=Q := by
  simp [momentDivisors]

/-- The actual rational-translate spacing kernel is integrable. -/
theorem momentSpacingKernel_integrable (Q : ℕ) {X Δ : ℝ} (hX : 0≤X) :
    Integrable (momentSpacingKernel Q X Δ) AddCircle.haarAddCircle := by
  let C (x : UnitAddCircle) : ℂ := (momentSpacingBase X Δ x:ℂ)
  have hi : Integrable C AddCircle.haarAddCircle := by
    have hc : Continuous (fun x : UnitAddCircle => (1+X*‖x‖)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun x => by positivity)
    have hcc := Complex.continuous_ofReal.comp hc
    have hv := hcc.integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle)
      (HasCompactSupport.of_compactSpace _)
    let U := {x : UnitAddCircle | ‖x‖≤Δ}
    have hm : MeasurableSet U := measurableSet_le continuous_norm.measurable measurable_const
    convert hv.indicator hm using 1
    ext x
    by_cases hx : x∈U
    · have hx' : ‖x‖≤Δ := hx
      simp only [C,momentSpacingBase,ite_eq_left hx',Set.indicator_of_mem hx,Function.comp_apply]
    · have hx' : ¬‖x‖≤Δ := hx
      simp only [C,momentSpacingBase,ite_eq_right hx',Set.indicator_of_notMem hx,Complex.ofReal_zero]
  change Integrable (momentRationalTranslate Q C) AddCircle.haarAddCircle
  rw [momentRationalTranslate]
  apply integrable_finsetSum'
  intro d _
  let : NeZero (d.val+1) := ⟨Nat.succ_ne_zero _⟩
  rw [momentTranslateTerm]
  let q := d.val+1
  have hh := integrable_finsetSum' (μ:=AddCircle.haarAddCircle) (s:=(univ : Finset (ZMod q)))
    (f:=fun a x => (q:ℂ)⁻¹*C (x+ZMod.toAddCircle a))
    (fun a _ => (hi.comp_add_right (ZMod.toAddCircle a)).const_mul _)
  convert hh using 1
  funext x
  rw [Finset.sum_apply]
  rfl

/-- Bourgain's three terms already hold for the exact smoothed pair
sum, with no analytic input beyond separation of the actual phases. -/
theorem momentSpacing_smoothed_pair_bound {σ A : ℝ} (hσ : 0<σ) :
    ∃ K : ℝ, 0<K ∧ ∀ {N Q : ℕ}, 0<N → 0<Q →
      ∀ {Δ : ℝ}, 0≤Δ → Δ≤1/2 →
      ∀ {T : Finset UnitAddCircle},
        (∀ ⦃a b : UnitAddCircle⦄, a∈T → b∈T → a≠b → 1/(N:ℝ)≤‖a-b‖) →
      ‖∑ x∈T, ∑ y∈T, ∫ t : UnitAddCircle,
          momentFejer N (x-y-t)*momentSpacingKernel Q N Δ t ∂AddCircle.haarAddCircle‖ ≤
        (2*Real.log (1+(N:ℝ)*Δ)/N) *
          ((Q:ℝ)*(T.card:ℝ)^2 + 24*(Q:ℝ)^σ*N*T.card + K*N*(T.card:ℝ)^2*(Q:ℝ)^(-A)) := by
  obtain ⟨K,hK,hweighted⟩ := momentDivisors_weighted_positive_bound (A:=A) hσ
  refine ⟨2*K,by positivity,?_⟩
  intro N Q hN hQ Δ hΔ hhalf T hsep
  let L := 2*Real.log (1+(N:ℝ)*Δ)/N
  let w (n : ℕ) := ‖momentPhaseFourier T (-(n:ℤ))‖^2
  let V := (T.card:ℝ)^2
  let g (n : ℕ) := ((momentDivisors Q n).card:ℝ)*w n
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hL : 0≤L := by
    dsimp [L]
    have hl : 0≤Real.log (1+(N:ℝ)*Δ) := Real.log_nonneg (by nlinarith [mul_nonneg hn.le hΔ])
    positivity
  have hV (n : ℕ) : 0≤w n ∧ w n≤V :=
    ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (phase_energy_bound _ _) _⟩
  have henergy : (∑ n∈Ico 1 N, w n)≤12*(N:ℝ)*T.card := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => (hV n).1)).trans
      (momentPhaseFourier_energy_le hN hsep)
    intro n hn
    exact mem_range.mpr (mem_Ico.mp hn).2
  have hfreq : Ico 1 N = Icc 1 (N-1) := by
    ext n
    simp only [mem_Ico,mem_Icc]
    omega
  have hw : (∑ n∈Ico 1 N, g n) ≤ (Q:ℝ)^σ*(12*(N:ℝ)*T.card) +
      K*N*V*(Q:ℝ)^(-A) := by
    have h0 := hweighted Q (N-1) hQ w V (fun n _ => hV n)
    rw [←hfreq] at h0
    refine h0.trans (add_le_add (mul_le_mul_of_nonneg_left henergy (by positivity)) ?_)
    have hle : ((N-1:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N 1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK.le) (sq_nonneg _)) (by positivity)
  have hz : g 0=(Q:ℝ)*V := by simp [g,w,V,phase_energy_zero,momentDivisors_card_zero]
  have hi : Integrable (momentSpacingKernel Q N Δ) AddCircle.haarAddCircle :=
    momentSpacingKernel_integrable Q hn.le
  rw [momentFejer_pair_integral _ N hi T,norm_mul, norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (N:ℝ)⁻¹ * ∑ j∈range N, ∑ k∈range N, g ((j:ℤ)-k).natAbs * L := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => (norm_sum_le _ _).trans
        (sum_le_sum (fun k _ => ?_))))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        phase_energy_natAbs]
      have hh := norm_fourierCoeff_momentSpacingKernel_le hn hΔ hhalf Q ((j:ℤ)-k)
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
      dsimp [g,w,L]
      ring
    _ = (N:ℝ)⁻¹ * ((∑ j∈range N, ∑ k∈range N, g ((j:ℤ)-k).natAbs) * L) := by
      simp only [Finset.sum_mul]
    _ ≤ (N:ℝ)⁻¹ * ((N:ℝ)*(g 0 + 2*∑ n∈Ico 1 N, g n)*L) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (momentFejer_differences_count hN (fun n => by
          dsimp [g,w]; positivity)) hL) (by positivity)
    _ = L*(g 0 + 2*∑ n∈Ico 1 N, g n) := by field_simp
    _ ≤ _ := by
      rw [hz]
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2))) hL).trans_eq ?_
      dsimp [L,V]
      ring

end
end Patience.Sharp
