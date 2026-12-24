module
public import Patience.TourRootLower
public import Patience.UpperEnvelope

/-! # The simultaneous patience limit
For every fixed positive payoff bound, the unrestricted extremum and the
unique fully mixed extremum have the same sharp normalized root limit.
-/
open Filter Real
open scoped Topology
namespace Patience

/-- The two actual game extrema tend to q/2 at the scale √n in the nth root. -/
public theorem simultaneous_patience_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun n : ℕ => (Uq q n)^(1/(n:ℝ))/√(n:ℝ)) atTop (𝓝 ((q:ℝ)/2)) ∧
    Tendsto (fun n : ℕ => (Pq q n)^(1/(n:ℝ))/√(n:ℝ)) atTop (𝓝 ((q:ℝ)/2)) := by
  obtain ⟨L,hL,hl⟩ := TourLimit.root_eventually_lower hq
  have hu : Tendsto (fun n : ℕ => (n:ℝ)^(2/(n:ℝ))*((q:ℝ)/2)) atTop (𝓝 ((q:ℝ)/2)) := by
    have h := ((tendsto_rpow_div_mul_add 2 1 0 zero_ne_one).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const ((q:ℝ)/2)
    simpa only [Function.comp_def,one_mul,add_zero] using h
  have hb := (eventually_ge_atTop (4:ℕ)).mono (fun n hn => Upper.simultaneous_root_envelope hq hn)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hu (hl.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.1)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hu (hl.mono (fun _ h => h.2)) (hb.mono (fun _ h => h.2))⟩
end Patience
