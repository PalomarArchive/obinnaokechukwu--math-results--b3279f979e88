module
public import Patience.EqualizerConversionSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Closing the three groups of conversion signs
The Boolean bits in the first, middle and tail blocks are determined by
the level parity, a robust row sign and the tail vector respectively. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The actual conversion selector for one side in its forward group order. -/
@[expose] public noncomputable def conversionBits (δ : ℝ) (η : κ → Bool) (s : ι → ℝ) (f : κ → ℝ) :
    κ ⊕ (ι ⊕ κ) → Bool :=
  Sum.elim η (Sum.elim (fun i => positiveBit (-δ*s i)) (fun j => positiveBit (δ*f j)))

private theorem abs_innerFactor (δ : ℝ) (b : Bool) (hδ : |δ|=1) : |innerFactor δ b|=1 := by
  rw [innerFactor,abs_mul,hδ,one_mul]
  cases b <;> norm_num [bitEntry]

private theorem border_inner (q δ : ℝ) {α : Type*} [Fintype α] (I : α → Bool) (z : α → ℝ) (i : α) :
    borderVector q δ I z (.some i) = innerFactor δ (I i) * z i := by
  simp only [borderVector,borderSign,innerFactor]; ring

set_option maxHeartbeats 500000 in
/-- The first group actually has mass at least one over the reals, without
an integrality shortcut; the tail realizes one exactly. -/
public theorem conversion_inner_min [DecidableEq ι]
    (P : Matrix κ ι ℝ) (B : Matrix ι ι ℝ) (v : ι → ℝ) (e f : κ → ℝ)
    (a b : ι) (δ M T q : ℝ) (η : κ → Bool) (s : ι → ℝ) (r : κ → ℝ)
    (hδ : |δ|=1) (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hab : δ*B a b=M) (hT : 64 ≤ T)
    (hv : absMass (v-Pi.single b T) ≤ T/32)
    (hr : ∀ j, 1 ≤ |r j|) (hη : ∀ j, (2*bitEntry (η j)-1)*r j=|r j|)
    (hP : ∀ j, absMass (P j-Pi.single a (r j)) ≤ |r j|/64) (he : ∀ j, |e j| ≤ 2*|r j|)
    (hs : ∀ i, s i*s i=1) (ht : ∀ i, 1 ≤ s i*(B *ᵥ v) i)
    (hf : ∀ j, 1 ≤ |f j|) (hf1 : ∃ j, |f j|=1) :
    let z := conversionSide P B v e f
    let Y := borderVector q δ (conversionBits δ η s f) z
    (∀ i, 1 ≤ Y (.some i)) ∧ (∃ i, Y (.some i)=1) := by
  intro z Y
  have hd : δ*δ=1 := by rw [← sq,← sq_abs,hδ]; norm_num
  constructor
  · rintro (j|(i|j)) <;> change 1 ≤ borderVector _ _ _ _ _ <;> rw [border_inner]
    · let σ := innerFactor δ (η j)
      have hσ : |σ|=1 := abs_innerFactor δ (η j) hδ
      have hm : σ*(r j * B a b) = |r j| *M := by
        change δ*(2*bitEntry (η j)-1)*(r j*B a b)=_
        rw [← hη j,← hab]; ring
      have hr0 : r j ≠ 0 := fun eq => by have := hr j; norm_num [eq] at this
      have h₁ := (auxiliary_sign_shield B M hM hB a b (r j) T σ (e j) hr0 (by linarith)
        hσ hm (P j) v (hP j) hv (he j)).1
      have h₂ : |σ*e j| ≤ 2*|r j| := by rw [abs_mul,hσ,one_mul]; exact he j
      have h₃ : |r j| *M*T ≥ |r j| *1*64 := by gcongr
      change 1 ≤ σ*(P j ⬝ᵥ (B *ᵥ v) + e j)
      rw [mul_add]; linarith [(abs_le.mp h₂).1,hr j]
    · change 1 ≤ innerFactor δ (positiveBit (-δ*s i)) * (-(B *ᵥ v) i)
      rw [innerFactor_middle _ _ _ hd (hs i)]; exact ht i
    · change 1 ≤ innerFactor δ (positiveBit (δ*f j)) * f j
      rw [innerFactor_of_target _ _ hδ]; exact hf j
  · obtain ⟨j,hj⟩ := hf1
    refine ⟨.inr (.inr j),?_⟩
    change borderVector _ _ _ _ _ = 1
    rw [border_inner]
    exact (innerFactor_of_target _ _ hδ).trans hj

/-- The bit subtraction perturbs the original target by at most
16m³+m in the one-norm. -/
public theorem conversion_target_error [DecidableEq ι] (v : ι → ℝ) (j : ι → Bool) (b : ι) (T : ℝ)
    (h : ∀ i, 0 ≤ v i - (Pi.single b T : ι → ℝ) i ∧
      v i-(Pi.single b T : ι → ℝ) i ≤ 16*(Fintype.card ι : ℝ)^2) :
    absMass ((v-fun i => bitEntry (j i))-Pi.single b T) ≤
      16*(Fintype.card ι : ℝ)^3+Fintype.card ι := by
  calc _ ≤ ∑ _ : ι, (16*(Fintype.card ι : ℝ)^2+1) := by
         apply Finset.sum_le_sum
         intro i _
         obtain ⟨h₀,h₁⟩ := h i
         change |v i - bitEntry (j i) - (Pi.single b T : ι → ℝ) i| ≤ _
         apply abs_le.mpr
         have hnn : (0 : ℝ) ≤ 16*(Fintype.card ι : ℝ)^2 := by positivity
         cases hh : j i <;> simp [bitEntry] <;> constructor <;> linarith
       _ = _ := by simp; ring

end Patience
