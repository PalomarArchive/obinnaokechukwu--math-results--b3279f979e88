module

public import Patience.TourTail

/-! # A signed unit margin for the backward solution
The positive offset in the recurrence pays for all later, possibly adverse
signs. This gives the full unit margin in physical coordinates. -/
@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section

theorem signed_reverse_lower {s : ℕ} {b : ℝ} (hb : 2 ≤ b) (d z : Fin s → ℝ)
    (hd : ∀ i, 0 ≤ d i) (t : Fin s) (hbefore : ∀ i, i < t → z i = 0)
    (ht : z t = 1) (hafter : ∀ i, -1 ≤ z i) :
    d t ≤ ∑ i, z i * reverseCoeff b d i := by
  let c := reverseCoeff b d
  have hc := reverse_nonneg (by linarith : 0 ≤ b) d hd
  have h := reverse_dominates hb d hd t
  change d t + afterSum c t ≤ c t at h
  apply (le_sub_iff_add_le.mpr h).trans
  have he : c t = ∑ i, if i=t then c i else 0 := by simp
  rw [he,afterSum,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rcases lt_trichotomy i t with hi|hi|hi
  · simp [hi.ne,not_lt_of_gt hi,hbefore i hi]
  · subst i; simp [ht,c]
  · simp only [hi.ne',ite_false,hi,ite_true,zero_sub]
    have h1 := mul_le_mul_of_nonneg_right (hafter i) (hc i)
    simpa [c] using h1

variable {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
variable (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)

theorem grid_LT_mul (hc : ∀ i, H i 0=1) (a : Fin (k+1) → ℝ) (x : Fin (k+1) × Fin (k+1)) :
    ((gridFrame H hg).Lᵀ *ᵥ a) x = ((k+1:ℕ):ℝ)⁻¹ * a x.2 := by
  simp [mulVec,dotProduct,grid_L H hg hc,ite_mul]

theorem column_weight (b : ℝ) (hb : 0 ≤ b) (g : Fin (k+1)) :
    1 ≤ ((constantBlock k b)ᵀ *ᵥ (fun _ => (1:ℝ))) g := by
  simp only [constantBlock,transpose_add,transpose_one,add_mulVec,one_mulVec,Pi.add_apply,
    le_add_iff_nonneg_right]
  simp only [mulVec,dotProduct,transpose_apply,Matrix.mul_apply,mul_one]
  apply sum_nonneg
  intro _ _
  apply sum_nonneg
  intro _ _
  apply mul_nonneg
  · apply sum_nonneg
    intro _ _
    apply mul_nonneg
    · simp [incidence]; split <;> norm_num
    · rw [band_apply]; split <;> positivity
  · simp [incidence]; split <;> norm_num

theorem incidence_transpose_vec (w : Fin (k+1) → ℝ) :
    (incidence k)ᵀ *ᵥ w = fun t => w (grp k t) := by
  funext t; simp [mulVec,dotProduct,incidence,ite_mul]

def rowSign (x : Fin (k+1) × Fin (k+1)) (t : Fin (length k)) :=
  if grp k t = x.2 then H x.1 (col k t) else 0

theorem scaled_projection (a : Fin (length k) → ℝ) (x : Fin (k+1) × Fin (k+1)) (σ : ℝ) :
    ((k+1:ℕ):ℝ) * (σ * (((gridFrame H hg).Vᵀ *ᵥ a) x)) =
      ∑ i, (σ * rowSign H x i) * a i := by
  have hr : ((k+1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [mulVec,dotProduct,transpose_apply,grid_V,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : grp k i = x.2
  · simp only [h,ite_true,rowSign]
    field_simp
  · simp [h,rowSign]

theorem signed_projection (hk : 2 ≤ k) (hs : ∀ i j, H i j=1 ∨ H i j= -1)
    {b : ℝ} (hb : 2 ≤ b) (d : Fin (length k) → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x : Fin (k+1) × Fin (k+1)) :
    d (visit hk x.2) ≤
      ((k+1:ℕ):ℝ) * (firstSign hk H x * (((gridFrame H hg).Vᵀ *ᵥ reverseCoeff b d) x)) := by
  rw [scaled_projection]
  apply signed_reverse_lower hb d _ hd
  · intro i hi
    have hne : grp k i ≠ x.2 := by
      intro h
      have hm := visit_minimal hk i
      rw [h] at hm
      exact (not_lt_of_ge hm) hi
    simp [rowSign,hne]
  · simp only [rowSign, visit_grp,ite_true,firstSign]
    rcases hs x.1 (col k (visit hk x.2)) with h|h <;> norm_num [h]
  · intro i
    unfold rowSign firstSign
    rcases hs x.1 (col k (visit hk x.2)) with h|h <;>
      rcases hs x.1 (col k i) with h'|h' <;> by_cases he : grp k i = x.2 <;> norm_num [he,h,h']

/-- The actual transpose solve. The first sign determines the sign at each
main coordinate, with signed magnitude at least one. All pin values are ≤ −1. -/
theorem grid_backward_signs (hk : 2 ≤ k)
    (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)
    (hc : ∀ i, H i 0 = 1) (hr : ∀ j, H 0 j = 1)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (q : ℝ) (hb : 2 ≤ q*((k+1:ℕ):ℝ)/2) :
    ∃ l : (Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1) → ℝ,
      (gridPinned H hg q)ᵀ *ᵥ l = Sum.elim (fun _ => -1) (fun _ => 1) ∧
      (∀ x, 1 ≤ firstSign hk H x * l (.inl x)) ∧ ∀ g, l (.inr g) ≤ -1 := by
  let r : ℝ := ((k+1:ℕ):ℝ)
  let b := q*r/2
  let G := gridFrame H hg
  let W := constantBlock k b
  let p : Fin (k+1) → ℝ := fun _ => 1
  let w := fun g => r + (Wᵀ *ᵥ p) g
  let d := fun t => w (grp k t)
  let c := reverseCoeff b d
  let l := Sum.elim (G.Vᵀ *ᵥ c + G.Lᵀ *ᵥ p) (-w)
  have hrp : 0 < r := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hrne := ne_of_gt hrp
  have hbw : 0 ≤ b := by dsimp only [b,r]; linarith
  have hw (g) : r+1 ≤ w g := add_le_add_right (column_weight b hbw g) _
  have hd (t) : 0 ≤ d t := by dsimp only [d]; linarith [hw (grp k t)]
  have hf := read_directions H hg hr
  have he : (fun _ => -r) - Wᵀ *ᵥ p = -w := by funext g; dsimp [w]; ring
  have ha : -((resolvent _ b)ᵀ *ᵥ (groupRead 0 * G.U)ᵀ *ᵥ (-w)) = c := by
    rw [hf,mulVec_neg,mulVec_neg,neg_neg,incidence_transpose_vec]
    rfl
  have hrhs : G.Lᵀ *ᵥ (fun _ => -r) = fun _ => (-1:ℝ) := by
    funext x
    rw [grid_LT_mul H hg hc]
    change r⁻¹ * -r = -1
    field_simp
  refine ⟨l, ?_, ?_, ?_⟩
  · have hsol := G.phys_backward b W (groupRead 0)
      (read_constant H _ hg _ 0 hc (labels_constant k)) (fun _ => -r) p
    change (G.phys b W (groupRead 0))ᵀ *ᵥ Sum.elim
      (G.Vᵀ *ᵥ (-((resolvent _ b)ᵀ *ᵥ (groupRead 0 * G.U)ᵀ *ᵥ ((fun _ => -r) - Wᵀ *ᵥ p))) +
        G.Lᵀ *ᵥ p) ((fun _ => -r) - Wᵀ *ᵥ p) = Sum.elim (G.Lᵀ *ᵥ (fun _ => -r)) p at hsol
    rw [he,ha,hrhs] at hsol
    exact hsol
  · intro x
    let σ := firstSign hk H x
    have hσ : -1 ≤ σ := by rcases hs x.1 (col k (visit hk x.2)) with h|h <;> norm_num [σ, firstSign,h]
    have hp := signed_projection H hg hk hs hb d hd x
    change w (grp k (visit hk x.2)) ≤ r * (σ * (G.Vᵀ *ᵥ c) x) at hp
    rw [visit_grp] at hp
    change 1 ≤ σ * ((G.Vᵀ *ᵥ c) x + (G.Lᵀ *ᵥ p) x)
    rw [grid_LT_mul H hg hc]
    change 1 ≤ σ * ((G.Vᵀ *ᵥ c) x + r⁻¹ * 1)
    apply (mul_le_mul_iff_right₀ hrp).mp
    have huv : r⁻¹*r=1 := inv_mul_cancel₀ hrne
    calc
      r*1 ≤ σ + r * (σ * (G.Vᵀ *ᵥ c) x) := by linarith [hw x.2]
      _ = r * (σ * ((G.Vᵀ *ᵥ c) x + r⁻¹ * 1)) := by field_simp; ring
  · intro g
    change -w g ≤ -1
    linarith [hw g]

end
end Patience.Tour
