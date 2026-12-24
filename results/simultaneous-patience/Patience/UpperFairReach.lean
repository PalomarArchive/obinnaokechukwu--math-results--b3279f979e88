module
public import Patience.UpperFairAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact stationary fair reachability: product upper bound -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair

/-- Actual denominator-q transition grid, including the residual repeat probability. -/
@[expose] public def TransitionGrid {α β : Type*} (q : ℕ) (G : Game α β) : Prop :=
  ∀ i j, ∃ w l : ℕ, w+l ≤ q ∧ G.win i j=(w:ℝ)/q ∧ G.loss i j=(l:ℝ)/q

/-- In a game admitting exact stationary guarantees on both sides of one
half, there exists an actual pair of such strategies whose denominator
product is bounded by N³(q√(N−1))^(N−1). The quantifier on the output is
existential. All tests on opponent policies allow full history dependence. -/
public theorem fair_stationary_denominator_product {n q : ℕ} (hq : 0 < q)
    (G : Game (Fin (n+1)) (Fin (n+1))) (hG : TransitionGrid q G)
    (x₀ y₀ : Fin (n+1) → ℝ) (hx₀ : IsMixed x₀) (hy₀ : IsMixed y₀)
    (hr : RowHalf G x₀ hx₀) (hc : ColHalf G y₀ hy₀) :
    ∃ (x y : Fin (n+1) → ℝ) (hx : IsMixed x) (hy : IsMixed y) (dx dy : ℤ),
      RowHalf G x hx ∧ ColHalf G y hy ∧ 0 < dx ∧ 0 < dy ∧
      dx ∈ clearing x ∧ dy ∈ clearing y ∧
      (dx:ℝ)*(dy:ℝ) ≤ ((n:ℝ)+1)^3*((q:ℝ)*Real.sqrt n)^n := by
  classical
  choose w l hwl hW hL using hG
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => (w i j : ℤ) - (l i j : ℤ)
  let A := M.map (fun z : ℤ => (z:ℝ))
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := G.win+G.loss
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hm (i j) : |(M i j:ℝ)| ≤ q := by
    have hraw : (w i j:ℝ)+(l i j:ℝ) ≤ q := by exact_mod_cast hwl i j
    change |(((w i j:ℤ)-(l i j:ℤ):ℤ):ℝ)| ≤ _; push_cast
    exact abs_le.mpr ⟨by linarith only [hraw,Nat.cast_nonneg (α := ℝ) (w i j)],
      by linarith only [hraw,Nat.cast_nonneg (α := ℝ) (l i j)]⟩
  have hA : A=(q:ℝ) • (G.win-G.loss) := by
    ext i j; simp [A,M,hW,hL]; field_simp
  have hrow (u : Fin (n+1) → ℝ) : RowGuarantee A u 0 ↔ ∀ j,(u ᵥ* G.loss) j ≤ (u ᵥ* G.win) j := by
    simp only [RowGuarantee,hA,vecMul_smul,vecMul_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      mul_nonneg_iff_of_pos_left hq0,sub_nonneg]
  have hcol (v : Fin (n+1) → ℝ) : ColGuarantee A v 0 ↔ ColLocal G v := by
    simp only [ColGuarantee,ColLocal,hA,smul_mulVec,sub_mulVec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    constructor
    · intro h i; exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (h i) hq0)
    · intro h i; exact mul_nonpos_of_nonneg_of_nonpos hq0.le (sub_nonpos.mpr (h i))
  have hb (u : Fin (n+1) → ℝ) (j) : (u ᵥ* B) j=(u ᵥ* G.win) j+(u ᵥ* G.loss) j := by
    rw [show B=G.win+G.loss from rfl,vecMul_add]; rfl
  have hlocal := (rowHalf_iff G x₀ hx₀).1 hr
  obtain ⟨x,y,dx,dy,hx,ha,hy,hyc,hdx,hdy,hdxc,hdyc,hbd⟩ := exists_absorbing_pair M q
    (by exact_mod_cast hq) hm B (fun i j => add_nonneg (G.win_nn i j) (G.loss_nn i j)) x₀ y₀
    ⟨hx₀,(hrow _).2 hlocal.1⟩ (fun j => (hb _ j).symm ▸ hlocal.2 j) hy₀ ((hcol _).2 ((colHalf_iff G _ hy₀).1 hc))
  exact ⟨x,y,hx.1,hy,dx,dy,(rowHalf_iff G x hx.1).2 ⟨(hrow _).1 hx.2, fun j => (hb _ j) ▸ ha j⟩,
    (colHalf_iff G y hy).2 ((hcol _).1 hyc),hdx,hdy,hdxc,hdyc,hbd⟩

end Patience.Fair
