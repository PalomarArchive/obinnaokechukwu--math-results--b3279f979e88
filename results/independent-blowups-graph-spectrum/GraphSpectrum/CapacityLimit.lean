module

public import GraphSpectrum.Capacity
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-!
# The Shannon capacity limit (§2)

Concatenating two independent codes makes the negative logarithm of their
optimal sizes subadditive. Fekete's arithmetic-progression bound transports
any strict lower bound from a single block length to all large lengths.
-/

open Filter Topology

namespace GraphSpectrum

theorem capacity_limit {G : Graph} (hG : Nonempty G.V) :
    Tendsto (fun n : ℕ => ((G.power n).alpha : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 G.capacity) := by
  have hp (n : ℕ) : 0 < ((G.power n).alpha : ℝ) := by
    exact_mod_cast Graph.one_le_alpha (Graph.power_nonempty hG n)
  have sa : Subadditive (fun n => -Real.log ((G.power n).alpha : ℝ)) := by
    intro m n
    have hmul : ((G.power m).alpha : ℝ) * (G.power n).alpha ≤ (G.power (m+n)).alpha := by
      rw [(G.power_add m n).alpha_eq]
      exact_mod_cast Graph.alpha_strong_ge (G.power m) (G.power n)
    have h := Real.log_le_log (mul_pos (hp m) (hp n)) hmul
    rw [Real.log_mul (hp m).ne' (hp n).ne'] at h
    simpa only [neg_add] using neg_le_neg h
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hpos : 0 < a
    · have conv (n : ℕ) : a < ((G.power n).alpha : ℝ) ^ (1 / (n : ℝ)) ↔
          -Real.log ((G.power n).alpha : ℝ) / n < -Real.log a := by
        rw [← Real.log_lt_log_iff hpos (Real.rpow_pos_of_pos (hp n) _),
          Real.log_rpow (hp n), neg_div, neg_lt_neg_iff, one_div, div_eq_inv_mul]
      obtain ⟨_,⟨k,hk,rfl⟩,h⟩ := exists_lt_of_lt_csSup
        (show {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = ((G.power n).alpha : ℝ) ^ (1 / (n : ℝ))}.Nonempty
          from ⟨_,1,Nat.one_pos,rfl⟩) ha
      exact (sa.eventually_div_lt_of_div_lt hk.ne' ((conv k).1 h)).mono
        (fun n hn => (conv n).2 hn)
    · exact Eventually.of_forall fun n =>
        (le_of_not_gt hpos).trans_lt (Real.rpow_pos_of_pos (hp n) _)
  · intro a ha
    exact (eventually_gt_atTop 0).mono fun n hn => (G.root_le_capacity n hn).trans_lt ha

end GraphSpectrum
