module
public import Patience.EqualizerBorder
public import Patience.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The identity game
A square identity payoff matrix has a unique saddle point with both strategies
uniform. This is the positivity baseline used in the prescribed-rank estimates. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Affine payoff scaling and shifting preserve both strategy sets. -/
public theorem saddleAt_shiftPayoff {D : Matrix ι κ ℝ} (q : ℝ) (x : ι → ℝ) (y : κ → ℝ) (v : ℝ) :
    SaddleAt (shiftPayoff q D) x y ((q + v) / 2) ↔ SaddleAt D x y v := by
  constructor <;> rintro ⟨hx,hy,hr,hc⟩ <;> refine ⟨hx,hy,?_,?_⟩
  · intro j; have h := hr j
    rw [vecMul_shiftPayoff q D _ hx] at h; linarith
  · intro i; have h := hc i
    rw [shiftPayoff_mulVec q D _ hy] at h; linarith
  · intro j; rw [vecMul_shiftPayoff q D _ hx]; linarith [hr j]
  · intro i; rw [shiftPayoff_mulVec q D _ hy]; linarith [hc i]

/-- The identity has uniform strategies and value exactly the reciprocal of the order. -/
public theorem saddleAt_identity_iff [DecidableEq ι] [Nonempty ι]
    (x y : ι → ℝ) (v : ℝ) :
    SaddleAt (1 : Matrix ι ι ℝ) x y v ↔
      x = (fun _ => (Fintype.card ι : ℝ)⁻¹) ∧
      y = (fun _ => (Fintype.card ι : ℝ)⁻¹) ∧ v = (Fintype.card ι : ℝ)⁻¹ := by
  rw [← saddleAt_shiftPayoff 0, saddleAt_shift_iff 0 (1 : Matrix ι ι ℝ) isUnit_one
    (1 : ι → ℝ) 1 (fun _ => zero_lt_one) (fun _ => zero_lt_one) (vecMul_one _) (one_mulVec _)]
  have hu : normalizeMass (1 : ι → ℝ) = fun _ => (Fintype.card ι : ℝ)⁻¹ := by
    funext i; simp [normalizeMass]
  simp [hu]

/-- A normalized mass vector whose minimum is one has rank-one cost equal
to its original total mass. -/
public theorem rankCost_normalizeMass_one [Nonempty ι] (X : ι → ℝ)
    (h : ∀ i, 1 ≤ X i) (hX : ∃ i, X i = 1) :
    rankCost (normalizeMass X) 1 = ∑ i, X i := by
  obtain ⟨hmin, he⟩ := normalizeMass_minimum X h hX
  have hpos : 0 < ∑ i, X i :=
    Finset.sum_pos (fun i _ => zero_lt_one.trans_le (h i)) Finset.univ_nonempty
  simp only [rankCost, rankProb_one_eq_of_min _ (inv_pos.mpr hpos) he (fun i _ => hmin i), inv_inv]

/-- The rank-k cost of the uniform strategy is the order for every existing rank. -/
public theorem uniform_rankCost [Nonempty ι] {k : ℕ} (hk : 0 < k) (hn : k ≤ Fintype.card ι) :
    rankCost (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) k = Fintype.card ι := by
  classical
  let p := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hp (i : ι) : 0 < p i := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hu : positiveSupport p = Finset.univ := by ext i; simp [hp]
  cases k with
  | zero => omega
  | succ k =>
    have hlt : k < (positiveCoords p).length := by rw [length_positiveCoords, hu, Finset.card_univ]; omega
    change (rankProb p (k+1))⁻¹ = _
    rw [rankProb_succ_of_lt p hlt]
    obtain ⟨i, _, he⟩ := (mem_positiveCoords p).mp (List.getElem_mem (l := positiveCoords p) hlt)
    rw [← he]; exact inv_inv _

omit [Fintype ι] in
/-- The identity is an integral payoff game whenever the alphabet contains one. -/
public theorem identity_grid [DecidableEq ι] (q : ℕ) (hq : 0 < q) :
    IsPayoffGrid q (1 : Matrix ι ι ℝ) := by
  intro i j
  by_cases h : i = j
  · exact ⟨1, hq, by simp [Matrix.one_apply, h]⟩
  · exact ⟨0, Nat.zero_le _, by simp [h]⟩

end Patience
