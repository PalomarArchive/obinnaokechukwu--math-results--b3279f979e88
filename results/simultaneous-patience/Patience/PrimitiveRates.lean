module
public import Patience.PrimitiveRatesSparse
public import Patience.PrimitiveRatesBinary
public import Patience.PrimitiveRatesSum
/-! # All scalar cutoffs for the sparse and binary phases -/
@[expose] public section
namespace Patience.Primitive.Rates
open Filter Real
open scoped Topology
noncomputable section

/-- One cutoff works for every small or large prime and every binary-step codimension,
for the actual choices of T, g, l, and u; primality is unnecessary for the inequalities. -/
theorem phase_rates (K : ℝ) (hK : (2:ℝ)^44≤K) : ∀ᶠ h : ℕ in atTop,
    let u := trial K h
    0<u ∧ u≤1/2 ∧ 1024*log h≤u*h ∧
    (1-u)^(h/2)≤((h:ℝ)⁻¹)^20 ∧
    (∀ p : ℕ, 2≤p → (1/(p:ℝ)+exp 1/sqrt (u*bases h (turns h)))^(turns h)≤((h:ℝ)⁻¹)^20) ∧
    (∀ d : ℕ, 0<d → d≤turns h → 0<bases h d ∧ ∀ j<bases h d,j*d<gap h) ∧
    (∀ p d : ℕ, 2≤p → 65≤d → d≤turns h →
      ((p:ℝ)≤(h:ℝ)^(1/(4:ℝ)) →
        (1/(p:ℝ)+exp 1/sqrt ((1/2:ℝ)*bases h d))^d ≤ ((11/10:ℝ)/p)^d) ∧
      ((h:ℝ)^(1/(4:ℝ))≤(p:ℝ) →
        (1/(p:ℝ)+exp 1/sqrt ((1/2:ℝ)*bases h d))^d ≤ (2/quarter h)^65) ∧
      (h^6<p → (1/(p:ℝ)+exp 1/sqrt ((1/2:ℝ)*bases h d))^d ≤ ((h:ℝ)⁻¹)^15)) ∧
    (h:ℝ)^6*(turns h:ℝ)*(2/quarter h)^65 ≤ ((h:ℝ)⁻¹)^9 := by
  filter_upwards [eventually_room,eventually_trial K hK] with h hh ht
  dsimp only
  obtain ⟨hu,hu',he⟩ := ht
  have hl : 0≤log (h:ℝ) := zero_le_one.trans hh.logOne
  have hb := (mul_le_mul_of_nonneg_right hK hl).trans_eq he
  have hc := (mul_le_mul_of_nonneg_right (by norm_num : (1024:ℝ)≤2^44) hl).trans hb
  refine ⟨hu,hu',hc,early_sparse hh hu.le hu' hb,fun p hp => late_sparse hh hp hu.le hb,
    fun d hd hT => ⟨(bases_lower hh hd hT).1,fun _ hj => bases_budget hd hj⟩,?_,remaining_total hh⟩
  intro p d hp hd hT
  rw [← quarter_eq]
  exact ⟨small_binary hh (by omega) hT hp, remaining_binary hh hd hT, large_binary hh hd hT⟩

end
end Patience.Primitive.Rates
end
