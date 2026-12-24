module
public import Patience.UpperFairRepeat
public import Patience.UpperFairReach

/-! # Conditional payoff grids and deterministic transition grids -/
open Matrix
open scoped Matrix
namespace Patience.Fair
variable {α β : Type*}
@[expose] public def deterministic (G : Game α β) : Prop := ∀ i j,
  (G.win i j=1 ∧ G.loss i j=0) ∨ (G.win i j=0 ∧ G.loss i j=1) ∨
  (G.win i j=0 ∧ G.loss i j=0)

public theorem deterministic_of_grid_one (G : Game α β) (h : TransitionGrid 1 G) : deterministic G := by
  intro i j; obtain ⟨a,b,hc,hw,hl⟩:=h i j
  have he : (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=0 ∧ b=0) := by omega
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

@[expose] public noncomputable def conditionalPayoff (A : Matrix α β ℝ) (q : ℕ) : Matrix α β ℝ :=
  (q:ℝ)⁻¹ • A

public theorem conditional_bounded (A : Matrix α β ℝ) {q : ℕ} (hq : 0<q) (ha : IsPayoffGrid q A) :
    ∀ i j,0≤conditionalPayoff A q i j ∧ conditionalPayoff A q i j≤1 := by
  intro i j; obtain ⟨a,h,he⟩ := ha i j
  change 0≤(q:ℝ)⁻¹*A i j ∧ (q:ℝ)⁻¹*A i j≤1
  rw [he,inv_mul_eq_div]; exact ⟨by positivity,(div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast h)⟩

/-- A half repeat chance doubles the conditional grid denominator. -/
public theorem half_repeat_grid (A : Matrix α β ℝ) {q : ℕ} (hq : 0<q) (ha : IsPayoffGrid q A) :
    TransitionGrid (2*q) (repeatGame (conditionalPayoff A q) (conditional_bounded A hq ha)
      (1/2) (by norm_num) (by norm_num)) := by
  intro i j
  obtain ⟨a,hh,he⟩ := ha i j
  refine ⟨a,q-a,by omega,?_,?_⟩
  · change ((q:ℝ)⁻¹*A i j)*(1-1/2)=_
    rw [he]; push_cast; ring
  · change (1-(q:ℝ)⁻¹*A i j)*(1-1/2)=_
    rw [he,Nat.cast_sub hh]; push_cast; field_simp; ring

/-- Exact equivalence stated at the unscaled matrix's security level. -/
public theorem conditional_grid_strategies [Fintype α] [Fintype β] (A : Matrix α β ℝ) {q : ℕ}
    (hq : 0<q) (ha : IsPayoffGrid q A) {ρ : ℝ} (hρ : 0≤ρ) (hr : ρ<1)
    (x : α→ℝ) (y : β→ℝ) (hx : IsMixed x) (hy : IsMixed y) (v : ℝ) (hv : 0≤v) :
    let G := repeatGame (conditionalPayoff A q) (conditional_bounded A hq ha) ρ hρ hr
    ((∀ z : Policy α β β, v/q≤eventualWin G (stationary x hx) z) ↔ RowGuarantee A x v) ∧
    ((∀ z : Policy α β α, eventualWin G z (stationary y hy)≤v/q) ↔ ColGuarantee A y v) := by
  have h := repeat_game_strategies (conditionalPayoff A q) (conditional_bounded A hq ha)
    hρ hr x y hx hy (v:=v/q) (div_nonneg hv (Nat.cast_nonneg _))
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  simpa only [RowGuarantee,ColGuarantee,conditionalPayoff,vecMul_smul,smul_mulVec,Pi.smul_apply,
    smul_eq_mul,inv_mul_eq_div,div_le_div_iff_of_pos_right hq'] using h
end Patience.Fair
