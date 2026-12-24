module
public import Patience.ButsonMajorHarperPolylogPrefixSizing
public import Patience.ButsonMajorHarperPrimitiveTransfer

/-! # Harper's actual H=2001 Mangoldt prefix from the published density input -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Filter Set
open scoped Topology
noncomputable section

/-- The actual nonprincipal (possibly imprimitive) source prefix at
the common H=2001 contour cutoff. The sole source estimate assumed
here is the literal log-free Dirichlet zero count, plus genuine
nonvanishing of the given character on the displayed rectangle. -/
theorem smoothHarper_cutoff2001_prefix_of_density {D E : ℝ} (hD : 0<D) (hE : 0<E)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) :
    ∃ B : ℝ, 0<B ∧ ∀ (κ : ℕ), 120000000≤κ → 36028000*E≤(κ:ℝ) → ∀ c : ℝ, 80≤c →
      ∀ᶠ N : ℕ in atTop,
        let L := Real.log (N:ℝ)
        let y := saddleCutoff κ N
        let H := 2*L^16012
        let ε := 5*c/(4*Real.log y)
        4≤H ∧ 2≤y ∧ 0<ε ∧
        ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ≠1 →
          (m:ℝ)≤L^2001 → ∀ τ : ℝ, |τ|≤H/2 →
          smoothHarperZeroFree χ ε H →
          ∀ u ∈ Icc (y^((1/100):ℝ)) y,
            ‖smoothCharacterMangoldtMoment u χ ((τ:ℂ)*I)‖≤
              B*(u^(1-(9/10:ℝ)*ε)+(Real.log ((m:ℝ)*y*H))^2/H*u) := by
  obtain ⟨A,b,hA,hb,hP⟩ := smoothHarperPrimitive_prefix_of_density hD one_pos hE hDensity
  refine ⟨3*A+1,by positivity,?_⟩
  intro κ hκ hκE c hc
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually (smoothHarper_cutoff2001_prefix_sizing hκ hc hb hE hκE)] with N hSize
  let L := Real.log (N:ℝ)
  let y := saddleCutoff κ N
  let H := 2*L^16012
  let ε := 5*c/(4*Real.log y)
  change 4≤H ∧ 2≤y ∧ 0<ε ∧ ε≤1/2 ∧ _ at hSize
  obtain ⟨hH,hy,hε,hε₀,hSize⟩ := hSize
  refine ⟨hH,hy,hε,?_⟩
  intro m _ χ hχ hmL τ hτ hZF u hu
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hr : 0<χ.conductor :=
    Nat.pos_of_ne_zero fun h => hm.ne' ((DirichletCharacter.conductor_eq_zero_iff_level_eq_zero).mp h)
  have hrm := Nat.le_of_dvd hm χ.conductor_dvd_level
  let : NeZero χ.conductor := ⟨hr.ne'⟩
  have hψ : χ.primitiveCharacter≠1 := by
    intro h
    exact hχ (by rw [← χ.changeLevel_primitiveCharacter,h,DirichletCharacter.changeLevel_one])
  have hZψ : smoothHarperZeroFree χ.primitiveCharacter ε H := by
    intro _ s hs ht hz
    have hRe : 0<s.re := by linarith
    exact hZF s hs ht ((smoothCharacter_LFunction_eq_zero_iff_primitive χ hχ hRe).mpr hz)
  obtain ⟨huE,huε,huQ,hSizes,hdiff⟩ := hSize m χ.conductor hr hrm hmL τ hτ u hu
  have hMain := hP χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ
    τ H u ε hH huE hτ hε huε huQ hZψ
  let f := smoothCharacterMangoldtMoment u χ ((τ:ℂ)*I)
  let g := smoothCharacterMangoldtMoment u χ.primitiveCharacter ((τ:ℂ)*I)
  let K := u^(1-(9/10:ℝ)*ε)
  let Q := (u/H)*(Real.log ((m:ℝ)*y*H))^2
  have hu₁ : 1≤u := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).le.trans huE
  have hδ : ‖f-g‖≤K := (smoothHarper_imprimitive_prefix_difference χ τ hu₁).trans hdiff
  have hG : ‖g‖≤A*(3*K+2*Q) := by
    apply hMain.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    change Real.log (2*u)+(u/H)*(Real.log (2*u))^2+
      (u^((11/12):ℝ)*H^2+u/H)*(Real.log (16*((χ.conductor:ℝ)+1)*(|τ|+H+7)/b))^2 ≤
        2*(K+Q) at hSizes
    change K+Real.log (2*u)+(u/H)*(Real.log (2*u))^2+
      (u^((11/12):ℝ)*H^2+u/H)*(Real.log (16*((χ.conductor:ℝ)+1)*(|τ|+H+7)/b))^2 ≤
        3*K+2*Q
    linarith only [hSizes]
  change ‖f‖≤(3*A+1)*(K+(Real.log ((m:ℝ)*y*H))^2/H*u)
  calc
    _ = ‖(f-g)+g‖ := by rw [sub_add_cancel]
    _ ≤ ‖f-g‖+‖g‖ := norm_add_le _ _
    _ ≤ K+A*(3*K+2*Q) := add_le_add hδ hG
    _ ≤ (3*A+1)*(K+Q) := by
      have hQ : 0≤Q := by unfold Q; positivity
      nlinarith only [hQ,mul_nonneg hA.le hQ]
    _ = _ := by unfold Q; ring

end
end Patience.Sharp
