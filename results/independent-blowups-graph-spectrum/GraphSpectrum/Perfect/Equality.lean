module

public import GraphSpectrum.Perfect.Coloring
public import GraphSpectrum.Packing
public import GraphSpectrum.Capacity

@[expose] public section

/-! # Perfect graphs saturate the fractional packing bound (§6)

Replace each vertex by as many adjacent copies as the rounded weight
prescribes. The rounding error in the total is at most the graph order,
independently of the size of the palette.
-/

noncomputable section
open Finset
namespace GraphSpectrum
namespace Replication
variable {G : Graph} {w : G.V → ℝ}

/-- A feasible real packing gives integer demands with clique bound q. -/
theorem floor_budget (hw : G.Feasible w) (q : ℕ) :
    Budget G (fun x => ⌊(q : ℝ) * w x⌋₊) q := by
  intro C hC
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ C, (q : ℝ) * w x :=
      sum_le_sum fun x _ => Nat.floor_le (mul_nonneg hq (hw.nonneg x))
    _ ≤ q := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hq (hw.clique C hC)

/-- Rounding down at scale q loses at most one copy per vertex. -/
theorem floor_bound (hp : G.Perfect) (hw : G.Feasible w) (q : ℕ) :
    (q : ℝ) * G.mass w ≤ q * (G.alpha : ℝ) + G.card := by
  have hs := size_bound (replication hp (floor_budget hw q))
  unfold Graph.mass
  rw [mul_sum]
  calc
    _ ≤ ∑ x, ((⌊(q : ℝ) * w x⌋₊ : ℝ) + 1) :=
      sum_le_sum fun x _ => (Nat.lt_floor_add_one _).le
    _ ≤ q * (G.alpha : ℝ) + G.card := by
      rw [sum_add_distrib, ← Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact add_le_add_left (by exact_mod_cast hs) _

theorem packing_bound (hp : G.Perfect) (hw : G.Feasible w) :
    G.mass w ≤ G.alpha := by
  by_contra! h
  obtain ⟨q,hq⟩ := exists_nat_gt ((G.card : ℝ) / (G.mass w - G.alpha))
  have hlarge := (div_lt_iff₀ (sub_pos.mpr h)).mp hq
  rw [mul_sub] at hlarge
  linarith only [hlarge, floor_bound hp hw q]

end Replication

theorem perfect_packing (G : Graph) (h : G.Perfect) : G.kappa = (G.alpha : ℝ) := by
  obtain ⟨w, hw, he⟩ := G.optimal
  exact le_antisymm (he ▸ Replication.packing_bound h hw) (packing_spectral.alpha_le G)

theorem perfect_capacity (G : Graph) (h : G.Perfect) : G.capacity = G.kappa :=
  le_antisymm (packing_spectral.capacity_le G) ((perfect_packing G h).le.trans G.alpha_le_capacity)

end GraphSpectrum
