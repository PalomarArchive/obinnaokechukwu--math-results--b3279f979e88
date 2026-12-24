module

public import Patience.TourSolves

/-! # The forward sign witness from the first departure of each group -/
@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section
variable {k : ℕ} (hk : 2 ≤ k)

def visit (g : Fin (k+1)) := Classical.choose (first_departure hk g)

theorem visit_grp (g : Fin (k+1)) : grp k (visit hk g) = g := by
  apply Fin.ext
  exact congrArg Prod.fst (Classical.choose_spec (first_departure hk g)).1

theorem visit_time (g : Fin (k+1)) : (visit hk g : ℕ) = firstTime g :=
  (Classical.choose_spec (first_departure hk g)).2.1

theorem visit_minimal (t : Fin (length k)) : visit hk (grp k t) ≤ t :=
  (Classical.choose_spec (first_departure hk (grp k t))).2.2 t rfl

def visitBit (t : Fin (length k)) : ℝ := if t=visit hk (grp k t) then 1 else 0

@[simp] theorem visitBit_eq (g : Fin (k+1)) : visitBit hk (visit hk g) = 1 := by
  simp [visitBit,visit_grp]

theorem visitBit_nonneg (t : Fin (length k)) : 0 ≤ visitBit hk t := by
  unfold visitBit; split <;> norm_num

variable (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
variable (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)
def firstSign (x : Fin (k+1) × Fin (k+1)) := H x.1 (col k (visit hk x.2))

theorem synth_first : (gridFrame H hg).U *ᵥ visitBit hk = firstSign hk H := by
  funext x
  rw [mulVec, dotProduct, sum_eq_single (visit hk x.2),grid_U,visit_grp,visitBit_eq,ite_eq_left rfl,mul_one]
  · rfl
  · intro t _ ht
    by_cases h : x.2 = grp k t
    · have hne : t ≠ visit hk (grp k t) := h ▸ ht
      simp [visitBit,hne]
    · simp [h]
  · simp

theorem read_directions (hr : ∀ j, H 0 j = 1) :
    groupRead 0 * (gridFrame H hg).U = incidence k := by
  ext g t; simp [read_mul,incidence,hr]

theorem constants_copy (hc : ∀ i, H i 0 = 1) (w : Fin (k+1) → ℝ) (x : Fin (k+1) × Fin (k+1)) :
    ((gridFrame H hg).E *ᵥ w) x = w x.2 := by
  simp [mulVec,dotProduct,grid_E H hg hc,ite_mul]

def forwardCoeff (b : ℝ) := resolvent (length k) b *ᵥ visitBit hk

theorem forward_nonneg {b : ℝ} (hb : 0 ≤ b) (t : Fin (length k)) : 0 ≤ forwardCoeff hk b t := by
  change 0 ≤ ∑ i, resolvent _ b t i * visitBit hk i
  exact sum_nonneg fun i _ => mul_nonneg (by rw [resolvent_apply]; split <;> positivity)
    (visitBit_nonneg hk i)

theorem forward_grows {b : ℝ} (hb : 0 ≤ b) (t : Fin (length k)) :
    b^(t : ℕ) ≤ forwardCoeff hk b t := by
  let z := visit hk (0 : Fin (k+1))
  have hz : (z:ℕ)=0 := (visit_time hk 0).trans (by simp [firstTime])
  have he : resolvent (length k) b t z * visitBit hk z = b^(t:ℕ) := by
    simp [resolvent_apply,z,visit_time,firstTime]
  rw [←he]
  exact single_le_sum (f:=fun i => resolvent (length k) b t i * visitBit hk i)
    (fun i _ => mul_nonneg (by rw [resolvent_apply]; split <;> positivity) (visitBit_nonneg hk i))
    (mem_univ z)

theorem incidence_nonneg (a : Fin (length k) → ℝ) (ha : ∀ t, 0 ≤ a t) (g : Fin (k+1)) :
    0 ≤ (incidence k *ᵥ a) g := by
  unfold mulVec dotProduct
  exact sum_nonneg fun i _ => mul_nonneg (by unfold incidence; dsimp; split <;> norm_num) (ha i)

theorem incidence_dominates (a : Fin (length k) → ℝ) (ha : ∀ t, 0 ≤ a t) (t : Fin (length k)) :
    a t ≤ (incidence k *ᵥ a) (grp k t) := by
  have h := single_le_sum (f:=fun i => incidence k (grp k t) i * a i)
    (fun i _ => mul_nonneg (by unfold incidence; dsimp; split <;> norm_num) (ha i)) (mem_univ t)
  simpa [incidence,mulVec,dotProduct] using h

theorem direction_upper (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (a : Fin (length k) → ℝ) (ha : ∀ t, 0 ≤ a t) (x : Fin (k+1) × Fin (k+1)) :
    ((gridFrame H hg).U *ᵥ a) x ≤ (incidence k *ᵥ a) x.2 := by
  simp only [mulVec,dotProduct]
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_right _ (ha t)
  simp only [grid_U,incidence,of_apply]
  by_cases he : x.2 = grp k t
  · simp only [he,ite_true]
    rcases hs x.1 (col k t) with h|h <;> norm_num [h]
  · simp [he]

theorem constantBlock_dominates {b : ℝ} (hb : 0 ≤ b) (a : Fin (k+1) → ℝ)
    (ha : ∀ g, 0 ≤ a g) (g : Fin (k+1)) : a g ≤ (constantBlock k b *ᵥ a) g := by
  simp only [constantBlock,add_mulVec,one_mulVec,Pi.add_apply,le_add_iff_nonneg_right]
  simp only [mulVec,dotProduct,Matrix.mul_apply,transpose_apply]
  apply sum_nonneg
  intro j _
  apply mul_nonneg _ (ha j)
  apply sum_nonneg
  intro t _
  apply mul_nonneg
  · apply sum_nonneg
    intro u _
    apply mul_nonneg
    · simp [incidence]; split <;> norm_num
    · rw [band_apply]; split <;> positivity
  · simp [incidence]; split <;> norm_num

/-- In the actual pinned matrix the forward vector is ≤−1 on the physical rows,
≥1 at every pin, and one pin witnesses the full terminal growth. -/
theorem grid_forward_signs (hc : ∀ i, H i 0 = 1) (hr : ∀ j, H 0 j = 1)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (q : ℝ) (hq : 0 ≤ q) :
    let b := q*((k+1:ℕ):ℝ)/2
    ∃ f : (Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1) → ℝ,
      gridPinned H hg q *ᵥ f = Sum.elim (firstSign hk H) (fun _ => -1) ∧
      (∀ x, f (.inl x) ≤ -1) ∧ (∀ g, 1 ≤ f (.inr g)) ∧
      ∃ g, b^(length k-1) ≤ f (.inr g) := by
  intro b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let G := gridFrame H hg
  let W := constantBlock k b
  let a := forwardCoeff hk b
  let u := G.U *ᵥ a
  let v := incidence k *ᵥ a
  let y := fun g => 1 + v g
  have ha := forward_nonneg hk hb
  have hv := incidence_nonneg a ha
  have hy : ∀ g, 0 ≤ y g := fun g => by dsimp [y]; linarith [hv g]
  have hFu : groupRead 0 *ᵥ u = v := by
    rw [show u = G.U *ᵥ a from rfl, mulVec_mulVec, read_directions H hg hr]
  have hc1 : (fun _ => (-1:ℝ)) - (groupRead 0 *ᵥ u) = -y := by
    rw [hFu]; funext g; dsimp [y]; ring
  let f := Sum.elim (u+G.E *ᵥ (-y)) (W *ᵥ y)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have he := G.phys_forward b W (groupRead 0)
      (read_constant H _ hg _ 0 hc (labels_constant k)) (visitBit hk) (fun _ => -1)
    change G.phys b W (groupRead 0) *ᵥ Sum.elim (u + G.E *ᵥ ((fun _ => (-1:ℝ)) - (groupRead 0 *ᵥ u)))
      (-(W *ᵥ ((fun _ => (-1:ℝ)) - (groupRead 0 *ᵥ u)))) =
      Sum.elim (G.U *ᵥ visitBit hk) _ at he
    rw [hc1,mulVec_neg y W,neg_neg] at he
    change G.phys b W _ *ᵥ f = Sum.elim ((gridFrame H hg).U *ᵥ visitBit hk) _ at he
    rw [synth_first] at he
    exact he
  · intro x
    change u x + (G.E *ᵥ (-y)) x ≤ -1
    rw [constants_copy H hg hc]
    have hu := direction_upper H hg hs a ha x
    change u x ≤ v x.2 at hu
    change u x + -(1 + v x.2) ≤ -1
    linarith
  · intro g
    have h := constantBlock_dominates hb y hy g
    change 1 ≤ (W *ᵥ y) g
    exact le_trans (by dsimp [y]; linarith [hv g]) h
  · have hp : 0 < length k := by rw [length_eq]; positivity
    let t : Fin (length k) := ⟨length k-1, by omega⟩
    refine ⟨grp k t, ?_⟩
    calc
      b^(length k-1) ≤ a t := forward_grows hk hb t
      _ ≤ v (grp k t) := incidence_dominates a ha t
      _ ≤ y (grp k t) := by dsimp [y]; linarith
      _ ≤ _ := constantBlock_dominates hb y hy _

end
end Patience.Tour
