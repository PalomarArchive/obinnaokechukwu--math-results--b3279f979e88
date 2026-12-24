module
public import Patience.ButsonMinorMomentSpacingBound
public import Patience.ButsonMinorMomentDuality

/-! The separated-value count from a pruned pair majorant: combine
Harper's exact Halász–Montgomery expansion and harmonic spacing. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- If a pruned pointwise estimate supplies the actual rational
reciprocal-distance kernel plus a pairwise absorbable error, the
three-term harmonic bound directly gives the stated cardinal bound
once both quadratic terms fit within the stated budget. -/
theorem smoothCircleWave_large_values_spacing {σ A : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ, 0<C ∧
      ∀ {N Q R : ℕ} (_hN : 0<N) (_hQ : 0<Q) {Δ : ℝ},
      1/(N:ℝ)≤Δ → Δ≤1/2 →
      ∀ {y γ L : ℝ}, 0<γ → 0≤L →
      ∀ (θ : Fin R→ℝ),
        (∀ r, γ*(friables N y).card≤‖smoothCircleWave N y (θ r)‖) →
        (∀ r s, r≠s → 1/(N:ℝ)≤‖(((θ r-θ s):ℝ):UnitAddCircle)‖) →
        (∀ r s, ‖smoothCircleWave N y (θ r-θ s)‖≤
          ((friables N y).card:ℝ)*(γ^2/2+
            L*(momentSpacingKernel Q N Δ (((θ r-θ s):ℝ):UnitAddCircle)).re)) →
        C*L*Real.log (1+(N:ℝ)*Δ)*((Q:ℝ)/N+(Q:ℝ)^(-A))≤γ^2/4 →
        (R:ℝ)≤4*C*L*Real.log (1+(N:ℝ)*Δ)*(Q:ℝ)^σ/γ^2 := by
  obtain ⟨C,hC,hCbound⟩ := momentSpacing_pair_bound (A:=A) hσ
  refine ⟨C,hC,?_⟩
  intro N Q R hN hQ Δ hΔ hhalf y γ L hγ hL θ hlarge hsep hpair hbudget
  classical
  let P : ℝ := (friables N y).card
  let B := Real.log (1+(N:ℝ)*Δ)
  let K (x : UnitAddCircle) : ℝ := (momentSpacingKernel Q N Δ x).re
  have hNReal : (0:ℝ)<N := by exact_mod_cast hN
  have hP : 0<P := by dsimp [P]; exact_mod_cast friable_count_pos hN y
  have hB : 0≤B := Real.log_nonneg (by
    have := mul_nonneg hNReal.le ((by positivity : 0≤1/(N:ℝ)).trans hΔ)
    linarith)
  let f (r : Fin R) : UnitAddCircle := (θ r:UnitAddCircle)
  have hf : Function.Injective f := by
    intro r s hrs
    by_contra hne
    have h := hsep r s hne
    change ((θ r:ℝ):UnitAddCircle)=((θ s:ℝ):UnitAddCircle) at hrs
    rw [AddCircle.coe_sub,hrs,sub_self,norm_zero] at h
    exact (not_le_of_gt (by positivity : 0<1/(N:ℝ))) h
  let e : Fin R ↪ UnitAddCircle := ⟨f,hf⟩
  let T : Finset UnitAddCircle := univ.map e
  have hT : T.card=R := by simp [T]
  have hTsep : ∀ ⦃a b : UnitAddCircle⦄, a∈T → b∈T → a≠b → 1/(N:ℝ)≤‖a-b‖ := by
    intro a b ha hb hab
    obtain ⟨r,_,rfl⟩ := mem_map.mp ha
    obtain ⟨s,_,rfl⟩ := mem_map.mp hb
    have hrs : r≠s := fun h => hab (congrArg e h)
    simpa only [e,f,Function.Embedding.coeFn_mk,AddCircle.coe_sub] using hsep r s hrs
  have hg := hCbound hN hQ hΔ hhalf hTsep
  have he : (∑ a∈T,∑ b∈T,K (a-b))=∑ r : Fin R,∑ s : Fin R,
      K (((θ r-θ s):ℝ):UnitAddCircle) := by
    simp only [T,Finset.sum_map,e,f,Function.Embedding.coeFn_mk,AddCircle.coe_sub]
  change (∑ a∈T,∑ b∈T,K (a-b))≤_ at hg
  rw [hT,he] at hg
  have hx := smoothCircleWave_large_values_duality hN y γ hγ θ hlarge
  have hp : γ^2*(R:ℝ)^2*P ≤
      P*((R:ℝ)^2*(γ^2/2)+L*(∑ r : Fin R,∑ s : Fin R,
        K (((θ r-θ s):ℝ):UnitAddCircle))) := by
    refine hx.trans ((sum_le_sum fun r _ => (sum_le_sum fun s _ => hpair r s)).trans_eq ?_)
    change (∑ r : Fin R,∑ s : Fin R,P*(γ^2/2+L*K (((θ r-θ s):ℝ):UnitAddCircle)))=_
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    ring
  have hfinal : γ^2*(R:ℝ)^2≤(R:ℝ)^2*(γ^2/2)+
      (C*L*B)*((R:ℝ)*(Q:ℝ)^σ+(R:ℝ)^2*((Q:ℝ)/N+(Q:ℝ)^(-A))) := by
    have hp' : γ^2*(R:ℝ)^2≤(R:ℝ)^2*(γ^2/2)+L*
        (∑ r : Fin R,∑ s : Fin R,K (((θ r-θ s):ℝ):UnitAddCircle)) := by
      apply le_of_mul_le_mul_left _ hP
      simpa only [mul_comm P] using hp
    refine hp'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg hL) _ |>.trans_eq ?_)
    dsimp [B]
    ring
  have hslack := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (R:ℝ))
  change C*L*B*((Q:ℝ)/N+(Q:ℝ)^(-A))*(R:ℝ)^2≤_ at hslack
  have hr : 0<R ∨ R=0 := by omega
  rcases hr with hr | rfl
  · have hrR : (0:ℝ)<R := by exact_mod_cast hr
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).2
    apply le_of_mul_le_mul_right _ hrR
    change (R:ℝ)*γ^2*(R:ℝ)≤(4*C*L*B*(Q:ℝ)^σ)*(R:ℝ)
    nlinarith only [hfinal,hslack]
  · push_cast
    change 0≤4*C*L*B*(Q:ℝ)^σ/γ^2
    positivity

end
end Patience.Sharp
