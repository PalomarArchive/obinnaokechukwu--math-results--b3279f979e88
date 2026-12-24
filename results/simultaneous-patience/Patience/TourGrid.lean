module

public import Patience.TourEntry
public import Patience.TourAdjacency
public import Mathlib.Tactic.Ring

/-! # The tour block matrix in the payoff grid
In internal coordinates a single transition shifts by b. In physical coordinates
its constant part and its sign part combine entrywise to give either 0 or 2b/r.
The nonrepetition theorem prevents different transitions from adding in a block.
-/

@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section

private theorem shift_sandwich {s : ℕ} {I J : Type*} (A : Matrix I (Fin s) ℝ)
    (B : Matrix (Fin s) J ℝ) (b : ℝ) (i : I) (j : J) :
    (A * band s b 1 * B) i j =
      ∑ z : Fin s × Fin s, if (z.2 : ℕ) = (z.1 : ℕ)+1
        then b * A i z.2 * B z.1 j else 0 := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,band_apply,pow_one,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> ring

/-- Group containing the departing sign column at time t. -/
def grp (k : ℕ) (t : Fin (length k)) := (labels k (Sum.inl t)).2

/-- Number of its nonconstant Hadamard column. -/
def col (k : ℕ) (t : Fin (length k)) := (labels k (Sum.inl t)).1

def incidence (k : ℕ) : Matrix (Fin (k+1)) (Fin (length k)) ℝ :=
  Matrix.of fun g t => if g = grp k t then 1 else 0

/-- Counts only genuine transitions; the edge closing the walk is omitted. -/
def constantBlock (k : ℕ) (b : ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  1 + incidence k * band (length k) b 1 * (incidence k)ᵀ

abbrev gridFrame {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1) :=
  hadamardFrame H (Nat.succ_pos k) hg (labels k)

variable {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
variable (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)

@[simp] theorem grid_U (p : Fin (k+1) × Fin (k+1)) (t : Fin (length k)) :
    (gridFrame H hg).U p t = if p.2 = grp k t then H p.1 (col k t) else 0 := rfl

@[simp] theorem grid_V (t : Fin (length k)) (p : Fin (k+1) × Fin (k+1)) :
    (gridFrame H hg).V t p =
      if grp k t = p.2 then ((k+1 : ℕ) : ℝ)⁻¹ * H p.1 (col k t) else 0 := rfl

theorem grid_E (hc : ∀ i, H i 0 = 1) (p : Fin (k+1) × Fin (k+1)) (g : Fin (k+1)) :
    (gridFrame H hg).E p g = if p.2 = g then 1 else 0 := by
  change (if p.2=g then H p.1 0 else 0) = _
  rw [hc]

theorem grid_L (hc : ∀ i, H i 0 = 1) (g : Fin (k+1)) (p : Fin (k+1) × Fin (k+1)) :
    (gridFrame H hg).L g p = if g=p.2 then ((k+1 : ℕ) : ℝ)⁻¹ else 0 := by
  change (if g=p.2 then ((k+1 : ℕ) : ℝ)⁻¹ * H p.1 0 else 0) = _
  rw [hc,mul_one]

theorem grid_EI (hc : ∀ i, H i 0 = 1) (p : Fin (k+1) × Fin (k+1)) (t : Fin (length k)) :
    ((gridFrame H hg).E * incidence k) p t = if p.2 = grp k t then 1 else 0 := by
  simp [Matrix.mul_apply,grid_E H hg hc,incidence]

theorem grid_IL (hc : ∀ i, H i 0 = 1) (t : Fin (length k)) (p : Fin (k+1) × Fin (k+1)) :
    ((incidence k)ᵀ * (gridFrame H hg).L) t p =
      if grp k t = p.2 then ((k+1 : ℕ) : ℝ)⁻¹ else 0 := by
  simp [Matrix.mul_apply, grid_L H hg hc, incidence, ite_mul, eq_comm]

/-- Exactly the selector of the off-diagonal physical block (target,source). -/
def fires {k : ℕ} (target source : Fin (k+1)) (z : Fin (length k) × Fin (length k)) : Prop :=
  (z.2 : ℕ) = (z.1 : ℕ)+1 ∧ target = grp k z.2 ∧ grp k z.1 = source

instance {k : ℕ} (g h : Fin (k+1)) (z : Fin (length k) × Fin (length k)) :
    Decidable (fires g h z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem main_entry_sum (hc : ∀ i, H i 0 = 1) (b : ℝ)
    (x y : Fin (k+1) × Fin (k+1)) :
    ((gridFrame H hg).main b (constantBlock k b)) x y = (1 : Matrix _ _ ℝ) x y +
      ∑ z : Fin (length k) × Fin (length k),
        if fires x.2 y.2 z then
          (b / ((k+1 : ℕ) : ℝ))*(1-H x.1 (col k z.2)*H y.1 (col k z.1)) else 0 := by
  let G := gridFrame H hg
  have hm : G.main b (constantBlock k b) = 1 +
      ((G.E * incidence k) * band _ b 1 * ((incidence k)ᵀ * G.L) -
      G.U * band _ b 1 * G.V) := by
    simp [Frame.main,constantBlock,Matrix.mul_assoc]
    abel
  change (G.main b (constantBlock k b)) x y = _
  rw [hm, Matrix.add_apply, Matrix.sub_apply, shift_sandwich, shift_sandwich,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [G]
  rw [grid_EI H hg hc,grid_IL H hg hc,grid_U,grid_V]
  unfold fires
  split_ifs <;> simp_all [div_eq_mul_inv]; ring

theorem fires_unique {g h : Fin (k+1)} {v w : Fin (length k) × Fin (length k)}
    (hv : fires g h v) (hw : fires g h w) : v = w := by
  obtain ⟨hav,hgv,hhv⟩ := hv
  obtain ⟨haw,hgw,hhw⟩ := hw
  have he := next_groups_injective hav haw (hhv.trans hhw.symm) (hgv.symm.trans hgw)
  exact Prod.ext he (Fin.ext (by rw [hav,haw,he]))

theorem fires_ne {g h : Fin (k+1)} {v : Fin (length k) × Fin (length k)}
    (hv : fires g h v) : g ≠ h := by
  obtain ⟨ha,hg,hh⟩ := hv
  exact fun he => next_groups_ne v.1 v.2 ha (hh.trans (he.symm.trans hg))

/-- Identification with the source's explicit single transfer block. -/
theorem main_at_transition (hc : ∀ i, H i 0 = 1) (b : ℝ)
    {x y : Fin (k+1) × Fin (k+1)} {z : Fin (length k) × Fin (length k)}
    (hz : fires x.2 y.2 z) :
    ((gridFrame H hg).main b (constantBlock k b)) x y =
      (b / ((k+1 : ℕ) : ℝ))*(1-H x.1 (col k z.2)*H y.1 (col k z.1)) := by
  classical
  have hxy : x ≠ y := fun he => fires_ne hz (congrArg Prod.snd he)
  rw [main_entry_sum H hg hc, Matrix.one_apply_ne hxy, zero_add, Finset.sum_eq_single z,
    ite_eq_left hz]
  · intro w _ hw
    exact ite_eq_right (fun hf => hw (fires_unique hf hz))
  · simp

theorem main_away (hc : ∀ i, H i 0 = 1) (b : ℝ)
    {x y : Fin (k+1) × Fin (k+1)} (hno : ∀ z, ¬fires x.2 y.2 z) :
    ((gridFrame H hg).main b (constantBlock k b)) x y = (1 : Matrix _ _ ℝ) x y := by
  simp [main_entry_sum H hg hc, hno]

theorem main_grid (hc : ∀ i, H i 0 = 1) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (q : ℝ) (x y : Fin (k+1) × Fin (k+1)) :
    let b := q * ((k+1 : ℕ) : ℝ) / 2
    let v := ((gridFrame H hg).main b (constantBlock k b)) x y
    v = 0 ∨ v = 1 ∨ v = q := by
  classical
  dsimp only
  by_cases hz : ∃ z, fires x.2 y.2 z
  · obtain ⟨z,hz⟩ := hz
    rw [main_at_transition H hg hc _ hz]
    have hr : (((k+1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have he : (q * ((k+1 : ℕ) : ℝ) / 2) / ((k+1 : ℕ) : ℝ) = q/2 := by field_simp
    rw [he]
    rcases hs x.1 (col k z.2) with h|h <;> rcases hs y.1 (col k z.1) with h'|h' <;>
      rw [h,h'] <;> first | (left; ring; done) | (right; right; ring)
  · rw [main_away H hg hc _ (not_exists.mp hz), Matrix.one_apply]
    split <;> simp

/-- The original pinned matrix, not its adapted-coordinate form. -/
def gridPinned (q : ℝ) :=
  let b := q * ((k+1 : ℕ) : ℝ) / 2
  (gridFrame H hg).phys b (constantBlock k b) (groupRead 0)

theorem pinned_grid (hc : ∀ i, H i 0 = 1) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (q : ℝ) (x y : (Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1)) :
    let v := gridPinned H hg q x y
    v = 0 ∨ v = 1 ∨ v = q := by
  rcases x with x|x <;> rcases y with y|y
  · exact main_grid H hg hc hs q _ _
  · dsimp only [gridPinned, Frame.phys,fromBlocks_apply₁₂]
    rw [grid_E H hg hc]; split <;> simp
  · dsimp only [gridPinned, Frame.phys,fromBlocks_apply₂₁, groupRead, of_apply]
    split <;> simp
  · exact Or.inl rfl

theorem pinned_grid_det_sq (hc : ∀ i, H i 0 = 1) (q : ℝ) :
    (gridPinned H hg q).det^2 = 1 :=
  Frame.phys_det_sq _ _ _ _ (read_constant H _ hg _ 0 hc (labels_constant k))

end
end Patience.Tour
