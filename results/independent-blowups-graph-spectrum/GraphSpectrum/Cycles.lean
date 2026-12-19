module

public import GraphSpectrum.Capacity
public import GraphSpectrum.Cycles.Angles
public import GraphSpectrum.Cycles.Fourier
public import GraphSpectrum.Cycles.Packing
public import GraphSpectrum.Cycles.Tensor

@[expose] public section

/-!
# Odd cycles and the pentagon

The cycle assertion of §6.1 follows by applying the tensor estimate to the
real Fourier coordinates. For the pentagon, Shannon's five words attain the
resulting bound in the strong square.
-/

namespace GraphSpectrum
open Cycles

/-- Odd cycles of order at least five have a strict gap between Shannon
capacity and fractional packing. -/
theorem odd_cycle {r : ℕ} (ho : Odd r) (hr : 5 ≤ r) :
    (Graph.cycle r).kappa = (r : ℝ) / 2 ∧
    (Graph.cycle r).capacity ≤ r * Real.cos (Real.pi / r) / (1 + Real.cos (Real.pi / r)) ∧
    r * Real.cos (Real.pi / r) / (1 + Real.cos (Real.pi / r)) < (r : ℝ) / 2 := by
  let : NeZero r := ⟨by omega⟩
  let c := Real.cos (Real.pi / r)
  obtain ⟨hc, hc1⟩ : 0 < c ∧ c < 1 := angle_bounds hr
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨packing hr, ?_, ?_⟩
  · obtain ⟨u, hu, hd, hz⟩ := fourier_vectors hr c
    have hzero : weight c ((0 : ZMod r), true) = 1 + c := by simp [weight, add_comm]
    refine Graph.capacity_le_of_powers (show 0 ≤ r * c / (1 + c) by positivity) fun n _ => ?_
    rw [← hzero]
    exact tensor_bound (G := Graph.cycle r) u (weight c) (0, true) (r * c)
      (fun i => frequency_nonneg ho hr i.1) (by rw [hzero]; positivity)
      (by positivity) hu hd hz n
  · rw [div_lt_div_iff₀ (add_pos one_pos hc) (by norm_num)]
    nlinarith only [mul_lt_mul_of_pos_left hc1 hr']

/-- Shannon's words `(i, 2i)` form a code in the strong square of the pentagon. -/
private theorem pentagon_code : 5 ≤ ((Graph.cycle 5).power 2).alpha := by
  let word (i : Fin 5) (k : Fin 2) : Fin 5 := if k = 0 then i else 2 * i
  have code : ∀ i j, (∀ k, (Graph.cycle 5).conf (word i k) (word j k)) → i = j := by
    unfold Graph.conf Graph.cycle word
    decide
  have h := Graph.card_le_alpha_of_code (G := (Graph.cycle 5).power 2) (A := Fin 5) word
    fun i j hij => code i j ((Graph.conf_power (G := Graph.cycle 5) (word i) (word j)).mp hij)
  simpa only [Fintype.card_fin] using h

private theorem pentagon_bound :
    5 * Real.cos (Real.pi / 5) / (1 + Real.cos (Real.pi / 5)) = Real.sqrt 5 := by
  rw [Real.cos_pi_div_five, div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The Shannon capacity of the pentagon is the square root of five. -/
theorem pentagon_capacity : (Graph.cycle 5).capacity = Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · have upper := (odd_cycle (r := 5) (by decide) le_rfl).2.1
    push_cast at upper
    exact upper.trans_eq pentagon_bound
  · apply (Real.sqrt_le_left (Graph.cycle 5).capacity_nonneg).mpr
    exact le_trans (by exact_mod_cast pentagon_code) ((Graph.cycle 5).alpha_power_le_capacity_pow 2)

/-- The fractional packing number of the pentagon is five halves. -/
theorem pentagon_packing : (Graph.cycle 5).kappa = 5 / 2 := by
  simpa using packing (r := 5) le_rfl

end GraphSpectrum
