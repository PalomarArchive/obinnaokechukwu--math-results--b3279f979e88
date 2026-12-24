module
public import Patience.NashSimplex
public import Patience.EqualizerBimatrix
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! # Excess-payoff normalization and actual support-tight best replies -/
open Matrix Finset
@[expose] public section
namespace Patience.Bimatrix
open Gametheory
variable {ι : Type*} [Fintype ι]
noncomputable section

abbrev avg (p : finiteSimplex ℝ ι) (g : ι→ℝ) := ∑ i,p.1 i*g i
abbrev gain (p : finiteSimplex ℝ ι) (g : ι→ℝ) (i : ι) := max 0 (g i-avg p g)
theorem denom_pos (p : finiteSimplex ℝ ι) (g : ι→ℝ) :
    0<1+∑ i,gain p g i :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => le_max_left ..)

/-- Redistribute mass in proportion to the current strategy plus each
positive payoff improvement over its mean. -/
def response (p : finiteSimplex ℝ ι) (g : ι→ℝ) : finiteSimplex ℝ ι :=
  ⟨fun i => (p.1 i + gain p g i)/(1+∑ j,gain p g j), by
    refine ⟨fun i => div_nonneg (add_nonneg (p.2.1 i) (le_max_left ..)) (denom_pos p g).le,?_⟩
    rw [← Finset.sum_div,Finset.sum_add_distrib,p.2.2,div_self (denom_pos p g).ne']⟩

theorem response_continuous {Z : Type*} [TopologicalSpace Z]
    {p : Z→finiteSimplex ℝ ι} {g : Z→ι→ℝ} (hp : Continuous p) (hg : ∀ i,Continuous (fun z => g z i)) :
    Continuous (fun z => response (p z) (g z)) := by
  have hc (i : ι) : Continuous (fun z => (p z).1 i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp hp)
  have ha : Continuous (fun z => avg (p z) (g z)) := continuous_finsetSum _ fun i _ => (hc i).mul (hg i)
  have he (i : ι) : Continuous (fun z => gain (p z) (g z) i) := continuous_const.max ((hg i).sub ha)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((hc i).add (he i)).div (continuous_const.add (continuous_finsetSum _ fun j _ => he j))
    (fun z => (denom_pos (p z) (g z)).ne')

/-- A fixed response means each used action maximizes the player's
actual payoff; no existence or optimality hypothesis is imposed on g. -/
theorem best_of_response_fixed (p : finiteSimplex ℝ ι) (g : ι→ℝ) (H : response p g=p) :
    best p.1 g (avg p g) := by
  classical
  let T := ∑ i,gain p g i
  have eqn (i : ι) : p.1 i*T=gain p g i := by
    have h := congrArg (fun b : finiteSimplex ℝ ι => b.1 i) H
    change (p.1 i+gain p g i)/(1+T)=p.1 i at h
    rw [div_eq_iff (denom_pos p g).ne'] at h
    linarith only [h]
  obtain ⟨k,hkp,hkg⟩ := stdSimplex.wsum_magic_ineq (σ:=p) (f:=g) (c:=avg p g) rfl
  have hgk : gain p g k=0 := max_eq_left (sub_nonpos.mpr hkg)
  have ht : T=0 := (mul_eq_zero.mp ((eqn k).trans hgk)).resolve_left (ne_of_gt hkp)
  have hle (i : ι) : g i≤avg p g := by
    have hi := eqn i
    rw [ht,mul_zero] at hi
    exact sub_nonpos.mp ((le_max_right 0 _).trans_eq hi.symm)
  refine ⟨hle,?_⟩
  have hsum : ∑ i,p.1 i*g i=∑ i,p.1 i*avg p g := by
    rw [← Finset.sum_mul,p.2.2,one_mul]
  have heq := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hle i) (p.2.1 i))).mp hsum
  intro i hi
  exact mul_left_cancel₀ hi.ne' (heq i (Finset.mem_univ i))

end
end Patience.Bimatrix
end
