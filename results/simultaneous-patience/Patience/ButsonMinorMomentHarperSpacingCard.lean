module
public import Patience.ButsonMinorMomentSpacingBound

/-! Harper's final finite separated-count absorption, for an
actual localized reciprocal-distance spacing kernel. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The stock harmonic spacing estimate in the indexed phase
family form used by Proposition 3. -/
theorem harperSpacing_pair_indexed {σ A : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N Q R : ℕ}, 0<N → 0<Q → ∀ {Δ : ℝ}, 1/(N:ℝ)≤Δ → Δ≤1/2 →
      ∀ θ : Fin R→ℝ,
        (∀ r s, r≠s → 1/(N:ℝ)≤‖(((θ r-θ s):ℝ):UnitAddCircle)‖) →
        (∑ r : Fin R,∑ s : Fin R,
          (momentSpacingKernel Q N Δ (((θ r-θ s):ℝ):UnitAddCircle)).re) ≤
          C*log (1+(N:ℝ)*Δ)*
            ((R:ℝ)*(Q:ℝ)^σ+(R:ℝ)^2*((Q:ℝ)/N+(Q:ℝ)^(-A))) := by
  obtain ⟨C,hC,hbound⟩ := momentSpacing_pair_bound (A:=A) hσ
  refine ⟨C,hC,?_⟩
  intro N Q R hN hQ Δ hΔ hhalf θ hsep
  classical
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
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
  have hg := hbound hN hQ hΔ hhalf hTsep
  have he : (∑ a∈T,∑ b∈T,(momentSpacingKernel Q N Δ (a-b)).re) =
      ∑ r : Fin R,∑ s : Fin R,(momentSpacingKernel Q N Δ (((θ r-θ s):ℝ):UnitAddCircle)).re := by
    simp only [T,Finset.sum_map,e,f,Function.Embedding.coeFn_mk,AddCircle.coe_sub]
  rw [hT,he] at hg
  exact hg.trans_eq (by ring)

/-- Absorb the two quadratic spacing terms once their explicit
combined coefficient is at most v²/8. -/
theorem harperSpacing_card_from_localized_kernel {σ A : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N Q R : ℕ}, 0<N → 0<Q → ∀ {Δ : ℝ}, 1/(N:ℝ)≤Δ → Δ≤1/2 →
      ∀ {v L : ℝ}, 0<v → 0≤L → ∀ θ : Fin R→ℝ,
        (∀ r s, r≠s → 1/(N:ℝ)≤‖(((θ r-θ s):ℝ):UnitAddCircle)‖) →
        (v^2/4)*(R:ℝ)^2≤L*
          (∑ r : Fin R,∑ s : Fin R,
            (momentSpacingKernel Q N Δ (((θ r-θ s):ℝ):UnitAddCircle)).re) →
        C*L*log (1+(N:ℝ)*Δ)*((Q:ℝ)/N+(Q:ℝ)^(-A)) ≤v^2/8 →
        (R:ℝ)≤8*C*L*log (1+(N:ℝ)*Δ)*(Q:ℝ)^σ/v^2 := by
  obtain ⟨C,hC,hBound⟩ := harperSpacing_pair_indexed (A:=A) hσ
  refine ⟨C,hC,?_⟩
  intro N Q R hN hQ Δ hΔ hΔ1 v L hv hL θ hsep hlocal hBudget
  let W := log (1+(N:ℝ)*Δ)
  have hW : 0≤W := by
    dsimp [W]
    have hΔ0 := (by positivity : 0≤1/(N:ℝ)).trans hΔ
    exact log_nonneg (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hΔ0])
  have hH := hlocal.trans (mul_le_mul_of_nonneg_left (hBound hN hQ hΔ hΔ1 θ hsep) hL)
  have hS := mul_le_mul_of_nonneg_right hBudget (sq_nonneg (R:ℝ))
  change (v^2/4)*(R:ℝ)^2 ≤
    L*(C*W*((R:ℝ)*(Q:ℝ)^σ+(R:ℝ)^2*((Q:ℝ)/N+(Q:ℝ)^(-A)))) at hH
  change C*L*W*((Q:ℝ)/N+(Q:ℝ)^(-A))*(R:ℝ)^2≤_ at hS
  by_cases hR : R=0
  · subst R; push_cast; change 0≤8*C*L*W*(Q:ℝ)^σ/v^2; positivity
  · have hR0 : (0:ℝ)<R := by exact_mod_cast Nat.pos_of_ne_zero hR
    apply (le_div_iff₀ (sq_pos_of_pos hv)).2
    apply le_of_mul_le_mul_right _ hR0
    change (R:ℝ)*v^2*(R:ℝ)≤(8*C*L*W*(Q:ℝ)^σ)*(R:ℝ)
    nlinarith only [hH,hS]

end
end Patience.Sharp
