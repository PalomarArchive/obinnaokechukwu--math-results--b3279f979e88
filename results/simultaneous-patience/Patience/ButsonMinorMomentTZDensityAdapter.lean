module
public import Patience.ButsonMinorMomentDirichletMultiplicity
public import Patience.ButsonMinorMomentHarperDensityExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.NormNum

/-! Thorner–Zaman Corollary 6.1 implies the actual single inducing
character bound needed by Harper, with the 127 exponent unchanged.
The exact published counting theorem is still an explicit premise. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Real Set
open scoped Topology
noncomputable section

/-- The primitive single-character slice of Thorner–Zaman Corollary
6.1, with its exact cutoff, strict real-part threshold, full
multiplicity weights and the published ordinary-zero constants. -/
def sourceTZPrimitiveDensity127 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → χ≠1 →
    ∀ (Q σ : ℝ), 3≤Q → (q:ℝ)≤Q → 0≤σ → σ≤1 →
    ∀ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ=0 ∧ σ<ρ.re ∧ |ρ.im|≤Q) →
      (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℝ))≤
        1088*((10:ℝ)^421 * Q^127)^((1:ℝ)-σ)

/-- Exact 127-th power density for a fixed actual nonprincipal
character, with the actual conductor and closed real-part cutoff. -/
theorem source_tz_single_character_density127_of_primitive
    (hTZ : sourceTZPrimitiveDensity127) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ H σ : ℝ, 4≤H → (1:ℝ)/2≤σ → σ≤1 →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ=0 ∧ σ≤ρ.re ∧ |ρ.im|≤H) →
        (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℝ)) ≤
          (1088*(10:ℝ)^421) * ((χ.conductor:ℝ)*H)^(127*(1-σ)) := by
  intro q _ χ hχ H σ hH hσ hσ1 S hS
  let _ : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let ψ := χ.primitiveCharacter
  have hp : ψ≠1 := by
    intro h
    exact hχ (by rw [← χ.changeLevel_primitiveCharacter,(show χ.primitiveCharacter=1 from h),DirichletCharacter.changeLevel_one])
  let r : ℝ := χ.conductor
  let Q := max r H
  have hr : 1≤r := by
    change (1:ℝ)≤(χ.conductor:ℝ)
    exact_mod_cast (show (1:ℕ)≤χ.conductor from Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ))
  have hQ : 3≤Q := (by linarith : (3:ℝ)≤H).trans (le_max_right r H)
  have hQ0 : 0<Q := by linarith
  have hQbound : Q≤r*H :=
    max_le (le_mul_of_one_le_right (by linarith) (by linarith))
      (le_mul_of_one_le_left (by linarith) hr)
  let K : ℝ := (10:ℝ)^421 * Q^127
  have hK : 0<K := by dsimp [K]; positivity
  have hσ0 : 0<σ := by linarith
  have hS0 (ρ : ℂ) (hρ : ρ∈S) : 0<ρ.re := hσ0.trans_le (hS ρ hρ).2.1
  have hCount (u : ℝ) (hu0 : 0≤u) (huσ : u<σ) :
      (∑ ρ ∈ S, (analyticOrderNatAt ψ.LFunction ρ:ℝ)) ≤ 1088*K^((1:ℝ)-u) := by
    have hZeros (ρ : ℂ) (hρ : ρ∈S) :
        ψ.LFunction ρ=0 ∧ u<ρ.re ∧ |ρ.im|≤Q :=
      ⟨(smoothCharacter_LFunction_eq_zero_iff_primitive χ hχ (hS0 ρ hρ)).mp (hS ρ hρ).1,
       huσ.trans_le (hS ρ hρ).2.1,(hS ρ hρ).2.2.trans (le_max_right r H)⟩
    have h := hTZ χ.conductor ψ χ.primitiveCharacter_isPrimitive hp Q u hQ (le_max_left r H) hu0
      (huσ.le.trans hσ1) S hZeros
    simpa only [K,rpow_natCast] using h
  have hCont : Continuous (fun u : ℝ => (1088:ℝ)*K^((1:ℝ)-u)) :=
    continuous_const.mul ((continuous_const_rpow hK.ne').comp (continuous_const.sub continuous_id))
  have hAt : Tendsto (fun u : ℝ => (1088:ℝ)*K^((1:ℝ)-u)) (𝓝[<] σ)
      (𝓝 ((1088:ℝ)*K^((1:ℝ)-σ))) :=
    hCont.continuousAt.continuousWithinAt
  have hClosed := ge_of_tendsto hAt (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hσ0),self_mem_nhdsWithin]
      with u hu0 huσ
    exact hCount u (show 0<u from hu0).le huσ)
  calc
    _ = ∑ ρ∈S, (analyticOrderNatAt ψ.LFunction ρ:ℝ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [source_dirichletL_primitive_multiplicity χ hχ (hS0 ρ hρ)]
    _ ≤ 1088*K^((1:ℝ)-σ) := hClosed
    _ ≤ _ := by
      have hE : 0≤1-σ := by linarith
      have hE' : 1-σ≤1 := by linarith
      unfold K
      rw [mul_rpow (by positivity) (by positivity),
        show Q^(127:ℕ)=Q^(127:ℝ) by norm_num,← rpow_mul hQ0.le]
      have hC : (((10:ℝ)^421):ℝ)^(1-σ)≤(10:ℝ)^421 := by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
          (one_le_pow₀ (show (1:ℝ)≤10 by norm_num)) hE'
      have hh := rpow_le_rpow hQ0.le hQbound (show 0≤127*(1-σ) by positivity)
      exact (mul_assoc _ _ _).symm.le.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num)) hh
          (by positivity) (by positivity))

/-- A concrete exponent compatible with both shared cutoff-2000
consumers when using the generalized Harper case-(ii) bins. -/
theorem source_tz_harper_cutoff2001_parameters :
    45000≤(4575556000:ℕ) ∧ 18014*(2000*127)≤(4575556000:ℕ) := by
  decide

end
end Patience.Sharp
end
