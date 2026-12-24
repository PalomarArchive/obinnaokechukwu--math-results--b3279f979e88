module
public import Patience.UpperFairReach
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous fair patience and roundedness
Infinite roundedness is preserved inside each player's optimization.
The two infima refer to a single game, before taking the supremum over
fair grid games that admit exact stationary guarantees.
-/
open Set
open scoped ENNReal BigOperators
namespace Patience.Fair

/-- Least positive clearing integer, infinity for an irrational strategy. -/
@[expose] public noncomputable def roundedness {α : Type*} (p : α → ℝ) : ℝ≥0∞ :=
  ⨅ (d : {d : ℤ // 0<d ∧ d ∈ clearing p}), ENNReal.ofReal (d.val:ℝ)

public theorem roundedness_le {α : Type*} (p : α → ℝ) (d : ℤ) (hd : 0<d) (hp : d ∈ clearing p) :
    roundedness p ≤ ENNReal.ofReal (d:ℝ) :=
  iInf_le (fun (d : {d : ℤ // 0<d ∧ d ∈ clearing p}) => ENNReal.ofReal (d.val:ℝ)) ⟨d,hd,hp⟩

/-- A positive probability cleared by d is at least 1/d. -/
public theorem rankCost_le_clearing {α : Type*} [Fintype α] (p : α → ℝ) (d : ℤ)
    (hd : 0 < d) (hc : d ∈ clearing p) (k : ℕ) : rankCost p k ≤ (d:ℝ) := by
  cases k with
  | zero => simp [rankCost,hd.le]
  | succ k =>
    by_cases hk : k < (positiveCoords p).length
    · obtain ⟨i,hi,he⟩ := (mem_positiveCoords p).1 (List.getElem_mem (l := positiveCoords p) (n := k) hk)
      have hpos : (0:ℝ) < d := by exact_mod_cast hd
      obtain ⟨t,ht⟩ := hc i
      have ht0 : 0 < t := by exact_mod_cast (ht ▸ mul_pos hpos hi : (0:ℝ)<t)
      have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht0
      rw [rankCost,rankProb_succ_of_lt p hk,← he,← one_div]
      exact (div_le_iff₀ hi).mpr (ht1.trans_eq ht.symm)
    · rw [length_positiveCoords] at hk
      rw [rankCost_eq_zero_of_lt p (show (positiveSupport p).card < k+1 by omega)]
      exact_mod_cast hd.le

/-- The two exact stationary half guarantees are the inclusion criterion;
they imply the game value is one half without assuming global stopping. -/
@[expose] public def Admissible {n : ℕ} (q : ℕ) (G : Game (Fin n) (Fin n)) : Prop :=
  TransitionGrid q G ∧ ∃ (x y : Fin n → ℝ) (hx : IsMixed x) (hy : IsMixed y), RowHalf G x hx ∧ ColHalf G y hy

/-- Max over games (written as a supremum), of the smaller of the two
infima, each over all its player's exactly optimal stationary strategies. -/
@[expose] public noncomputable def fairWorst (q n : ℕ) (cost : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (G : {G : Game (Fin n) (Fin n) // Admissible q G}),
    min (⨅ (u : {u : Fin n → ℝ // ∃ hu : IsMixed u, RowHalf G.val u hu}), cost u.val)
        (⨅ (w : {w : Fin n → ℝ // ∃ hw : IsMixed w, ColHalf G.val w hw}), cost w.val)

@[expose] public noncomputable def F (q n : ℕ) : ℝ≥0∞ :=
  fairWorst q n (fun p => ENNReal.ofReal (rankCost p 1))

@[expose] public noncomputable def R (q n : ℕ) : ℝ≥0∞ := fairWorst q n roundedness

private theorem worst_le {q n : ℕ} (hq : 0 < q) (cost : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hcost : ∀ p d,0<d → d ∈ clearing p → cost p ≤ ENNReal.ofReal (d:ℝ)) :
    fairWorst q (n+1) cost ≤ ENNReal.ofReal (Real.sqrt (((n:ℝ)+1)^3*((q:ℝ)*Real.sqrt n)^n)) := by
  apply iSup_le; intro G
  obtain ⟨hG,x₀,y₀,hx₀,hy₀,hr,hc⟩ := G.property
  obtain ⟨x,y,hx,hy,dx,dy,hrow,hcol,hdx,hdy,hdxc,hdyc,hbd⟩ := fair_stationary_denominator_product hq G.val hG x₀ y₀ hx₀ hy₀ hr hc
  have hxr := iInf_le (fun u : {u : Fin (n+1) → ℝ // ∃ hu : IsMixed u, RowHalf G.val u hu} => cost u.val) ⟨x,hx,hrow⟩
  have hyr := iInf_le (fun u : {u : Fin (n+1) → ℝ // ∃ hu : IsMixed u, ColHalf G.val u hu} => cost u.val) ⟨y,hy,hcol⟩
  rcases le_total dx dy with hd|hd
  · apply (min_le_left _ _).trans (hxr.trans ((hcost _ _ hdx hdxc).trans (ENNReal.ofReal_le_ofReal ?_)))
    apply Real.le_sqrt_of_sq_le
    exact (by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by exact_mod_cast hdx.le) : (dx:ℝ)^2 ≤ (dx:ℝ)*(dy:ℝ)).trans hbd
  · apply (min_le_right _ _).trans (hyr.trans ((hcost _ _ hdy hdyc).trans (ENNReal.ofReal_le_ofReal ?_)))
    apply Real.le_sqrt_of_sq_le
    exact (by rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by exact_mod_cast hdy.le) : (dy:ℝ)^2 ≤ (dx:ℝ)*(dy:ℝ)).trans hbd

/-- The square-root finite bound holds for both source extrema. -/
public theorem fair_extrema_le_sqrt {q n : ℕ} (hq : 0 < q) :
    F q (n+1) ≤ ENNReal.ofReal (Real.sqrt (((n:ℝ)+1)^3*((q:ℝ)*Real.sqrt n)^n)) ∧
    R q (n+1) ≤ ENNReal.ofReal (Real.sqrt (((n:ℝ)+1)^3*((q:ℝ)*Real.sqrt n)^n)) :=
  ⟨worst_le hq _ (fun p d hd hc => ENNReal.ofReal_le_ofReal (rankCost_le_clearing p d hd hc 1)),
   worst_le hq _ roundedness_le⟩

end Patience.Fair
