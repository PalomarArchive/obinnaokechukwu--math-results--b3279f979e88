module
public import Patience.PrimitiveLastVolume
public import Patience.PrimitiveLastVolumeParameters
public import Patience.PrimitiveLastVolumeSigns

/-! # The real-volume part at every large available Hadamard order -/
open Filter Real Matrix
open scoped Matrix BigOperators Topology
namespace Patience.Primitive
open Rates

/-- For each fixed sufficiently large sparse-rate constant there is an
absolute loss coefficient uniform in h and in **all** positive grid sizes.
The same selected signs work for every q. Probabilities are those of the
actual sparse, fair-bit and unsigned-integer column experiment. -/
public theorem last_volume_available (K : ℝ) (hk : (2:ℝ)^44 ≤ K) :
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ h : ℕ in atTop, ∀ (hh : 0<h)
      (hu : 0≤trial K h) (hu' : trial K h≤1), Orders.Available h →
      ∃ S : Fin h → Fin (h-turns h) → Bool, ∀ q : ℕ, 0<q →
      (experiment (s:=h-turns h) (t:=turns h-64) (f:=65) hh (trial K h) hu hu').prob (fun x =>
        (lastIntegerHead q S x).det=0 ∨ log |((lastIntegerHead q S x).det:ℝ)| <
          Upper.phi q h-D*log (2*(h:ℝ))*log (2*(h:ℝ)*q)) ≤
        2/(h:ℝ)^3 + (1/2:ℝ)^64 + 64*((h:ℝ)⁻¹)^20 := by
  obtain ⟨A,hA,H⟩ := last_eventually_budget K hk
  let D := 20*A/log 2+3*101
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [eventually_room,H] with h room hr
  intro hh hu hu' hav
  obtain ⟨r,hr,hs,huB⟩ := hr
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have htN : 64≤turns h := by
    exact_mod_cast (by linarith [room.lower,room.logOne] : (64:ℝ)≤turns h)
  have hh1 : 1≤(h:ℝ) := by exact_mod_cast hh
  have htN' : turns h≤h := by
    have h1 := Real.sqrt_le_sqrt (by nlinarith : (h:ℝ)≤(h:ℝ)^2)
    rw [sqrt_sq hh'.le] at h1
    exact_mod_cast (by linarith [room.space,Nat.cast_nonneg (α:=ℝ) (turns h)] : (turns h:ℝ)≤h)
  obtain ⟨S,hort,hz⟩ := last_centered_signs hav (by omega : h-turns h<h)
  refine ⟨S,?_⟩
  intro q hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hs' : 16*(r:ℝ)^2≤(q:ℝ)^2*h := hs.trans (by
    have hq2 := pow_le_pow_left₀ zero_le_one hq1 2
    nlinarith [mul_le_mul_of_nonneg_right hq2 hh'.le])
  have ht' : (((turns h-64)+64 : ℕ):ℝ)≤101*log (2*(h:ℝ)) := by
    rw [Nat.sub_add_cancel htN]
    exact room.upper.trans (mul_le_mul_of_nonneg_left (log_le_log hh' (by linarith)) (by norm_num))
  exact last_volume_probability (L:=64) hh (by omega) hq S hort hz hs' _ hu hu' huB hA hr ht'

end Patience.Primitive
