module
public import Patience.EqualizerConversionSigns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Interfaces between the explicit digit chain and the game conversion
These quantitative hypotheses concern only the encoder and its integer
targets; none mention a game, an equilibrium, or its mass vector. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Binary selector as the actual real right-hand side. -/
@[expose] public noncomputable def bitVec {α : Type*} (u : α → Bool) : α → ℝ := fun i => bitEntry (u i)

/-- Delayed digits approximate a signed spike individually and in aggregate. -/
public structure EncodedSpike (P : Matrix κ ι ℝ) (a : ι) (r : κ → ℝ) (T γ : ℝ) : Prop where
  rowError : ∀ j, absMass (P j-Pi.single a (r j)) ≤ |r j|/64
  sumError : absMass (((1 : κ → ℝ) ᵥ* P)-1-Pi.single a γ) ≤ T/16

/-- The parity vector, sizes of rows of the chain and its final unit weight. -/
public structure ChainControl (R : Matrix κ κ ℝ) (η : κ → Bool) (r : κ → ℝ) (T : ℝ) : Prop where
  level : ∀ j, 1 ≤ |r j|
  aligned : ∀ j, (2*bitEntry (η j)-1)*r j=|r j|
  rowBound : ∀ j, absMass (R j) ≤ 2*|r j|
  sumBound : (∑ j, absMass (R j)) ≤ 4*T
  tailMin : ∀ j, 1 ≤ |(Rᵀ *ᵥ bitVec η) j|
  tailUnit : ∃ j, |(Rᵀ *ᵥ bitVec η) j|=1

/-- The sign search is uniform in all binary subtractions, before any
interdependent selector is chosen. -/
public structure RobustTarget (B : Matrix ι ι ℝ) (b : ι) (v s : ι → ℝ) (T : ℝ) : Prop where
  signSq : ∀ i, s i*s i=1
  margin : ∀ (j : ι → Bool) i, 1 ≤ s i*(B *ᵥ (v-bitVec j)) i
  error : ∀ j : ι → Bool, absMass ((v-bitVec j)-Pi.single b T) ≤ T/32

private theorem abs_bitVec {α : Type*} (η : α → Bool) (i : α) : |bitVec η i| ≤ 1 := by
  cases h : η i <;> norm_num [bitVec,bitEntry,h]

/-- The forward one-sided result combines the explicit encoder error, robust
margin, signed level, and known terminal weight. -/
public theorem conversion_forward_ready (R : Matrix κ κ ℝ) (P : Matrix κ ι ℝ) (B : Matrix ι ι ℝ)
    (η θ : κ → Bool) (j : ι → Bool) (s v : ι → ℝ) (r : κ → ℝ) (a b : ι) (T δ γ M q : ℝ)
    (hδ : |δ|=1) (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hab : δ*B a b=M)
    (hT : 64 ≤ T) (hγ : T/2 ≤ γ) (hγ' : γ ≤ T) (hq : 1 ≤ q)
    (hR : ChainControl R η r T) (hP : EncodedSpike P a r T γ) (hv : RobustTarget B b v s T) :
    let f := Rᵀ *ᵥ bitVec η
    let e := R *ᵥ bitVec θ
    let z := conversionSide P B (v-bitVec j) e f
    let Y := borderVector q δ (conversionBits δ η s f) z
    (∀ i, 1 ≤ Y i) ∧ (∃ i, Y i=1) ∧ M ≤ Y none ∧
    (∀ i, Y (some (.inr (.inl i))) = |(B *ᵥ (v-bitVec j)) i|) := by
  intro f e z Y
  have eh (k : κ) : |e k| ≤ 2*|r k| :=
    (abs_mulVec_binary R _ (abs_bitVec θ) k).trans (hR.rowBound k)
  obtain ⟨a₁,a₂⟩ := conversion_inner_min P B (v-bitVec j) e f a b δ M T q η s r hδ hM hB hab hT
    (hv.error j) hR.level hR.aligned hP.rowError eh hv.signSq (hv.margin j) hR.tailMin hR.tailUnit
  have ht := conversion_top_lower P B (v-bitVec j) e f a b δ M T γ q hδ hM hB hab hT hγ hγ' hq
    hP.sumError (hv.error j) ((abs_sum_mulVec_binary R _ (abs_bitVec θ)).trans hR.sumBound)
    ((abs_sum_transpose_mulVec_binary R _ (abs_bitVec η)).trans hR.sumBound)
  have ht' : M ≤ Y none := by
    have hb := mul_le_mul_of_nonneg_left (show 4 ≤ T^2 by nlinarith [sq_nonneg (T-2)]) (by linarith : 0 ≤ M)
    change M ≤ δ*((∑ i, conversionSide P B (v-bitVec j) e f i)-1/q)
    linarith
  refine ⟨fun i => ?_,?_,ht',?_⟩
  · cases i with
    | none => exact hM.trans ht'
    | some i => exact a₁ i
  · obtain ⟨i,hi⟩ := a₂
    exact ⟨some i,hi⟩
  · intro i
    have hd : δ*δ=1 := by rw [← sq,← sq_abs,hδ]; norm_num
    let t := (B *ᵥ (v-bitVec j)) i
    have hm : 0 ≤ s i*t := zero_le_one.trans (hv.margin j i)
    have he : innerFactor δ (positiveBit (-δ*s i)) * (-t) = s i*t := innerFactor_middle _ _ _ hd (hv.signSq i)
    have hav : |s i|=1 := by rcases mul_self_eq_one_iff.mp (hv.signSq i) with h|h <;> simp [h]
    have habs := abs_of_nonneg hm
    rw [abs_mul,hav,one_mul] at habs
    change -δ*(1-2*bitEntry (positiveBit (-δ*s i))) * (-t) = |t|
    rw [← show innerFactor δ (positiveBit (-δ*s i)) = -δ*(1-2*bitEntry (positiveBit (-δ*s i))) by
      unfold innerFactor; ring,he,habs]

end Patience
