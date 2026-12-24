module
public import Patience.EqualizerTourPadded
public import Patience.TourBackward

/-! # Euler-tour grid games at the exact padded order -/

open Matrix
open scoped Matrix BigOperators
namespace Patience.TourBorder
open Patience.Tour
/-- Proposition 3.1: from normalized Hadamard entries, no inverse, sign or
equilibrium hypotheses remain. The game is specified before solving, and
the coordinate/multiplicity claims all refer to this one game. -/
public theorem tour_game {k : ℕ} (hk : 3 ≤ k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)
    (hc : ∀ i, H i 0=1) (hr : ∀ i, H 0 i=1) (hs : ∀ i j, H i j=1 ∨ H i j= -1)
    (q p : ℕ) (hq : 0 < q) :
    let G := game q (padded H hg q p) (leftBits k p) (rightBits (by omega : 2≤k) H p)
    IsPayoffGrid q G ∧ ∃ x y Λ, (q*((k+1:ℕ):ℝ)/2)^((k+1)*k-1) ≤ Λ ∧ TourOutcome q G x y Λ := by
  intro G
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hk' : 4 ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k+1)
  have hb : 2 ≤ q*((k+1:ℕ):ℝ)/2 := by
    linarith [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (k+1))]
  obtain ⟨l,hl,hm,hp⟩ := grid_backward_signs (by omega : 2≤k) H hg hc hr hs q hb
  exact complete_of_backward (by omega) H hg hc hr hs q p hq l hl hm hp
end Patience.TourBorder
