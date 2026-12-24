module
public import Patience.EqualizerBorder
public import Patience.EqualizerConversionBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two auxiliary indices of the Euler construction
The two singletons are kept distinct. All entries in the core and all
selector bits depend on the input matrix and the two departure selectors
only; the inverse vectors occur solely in verification. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
namespace TourBorder
variable {ι : Type*} [Fintype ι]
public abbrev Aux (ι : Type*) := Unit ⊕ (ι ⊕ Unit)
public abbrev Action (ι : Type*) := Option (Aux ι)

/-- The real sign vector 2w-1 of a binary selector. -/
@[expose] public noncomputable def signVec (w : ι → Bool) (i : ι) : ℝ := 2*bitEntry (w i)-1
/-- The scalar product of a selector and a vector. -/
@[expose] public noncomputable def selectSum (w : ι → Bool) (f : ι → ℝ) : ℝ :=
  (fun i => bitEntry (w i)) ⬝ᵥ f
@[expose] public def selector (w : ι → Bool) : Aux ι → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun i => !(w i)) (fun _ => true))
@[expose] public noncomputable def core (A : Matrix ι ι ℝ) (w v : ι → Bool) : Matrix (Aux ι) (Aux ι) ℝ :=
  conversionCore (1 : Matrix Unit Unit ℝ) (Matrix.of (fun _ i => bitEntry (w i))) (Matrix.of (fun _ i => bitEntry (v i))) A
/-- Raw forward and transposed solutions with the two auxiliary indices. -/
@[expose] public noncomputable def front (w : ι → Bool) (f : ι → ℝ) : Aux ι → ℝ :=
  joinThree (fun _ => 1+selectSum w f) (-f) (fun _ => 1)
@[expose] public noncomputable def back (v : ι → Bool) (l : ι → ℝ) : Aux ι → ℝ :=
  joinThree (fun _ => 1) (-l) (fun _ => 1+selectSum v l)

variable [DecidableEq ι]
public theorem core_isUnit (A : Matrix ι ι ℝ) (w v : ι → Bool) (hA : IsUnit A) :
    IsUnit (core A w v) := conversionCore_isUnit _ _ _ _ isUnit_one hA

omit [Fintype ι] [DecidableEq ι] in
public theorem core_grid (q : ℕ) (hq : 0 < q) (A : Matrix ι ι ℝ) (w v : ι → Bool)
    (hA : IsPayoffGrid q A) : IsPayoffGrid q (core A w v) := by
  intro i j
  have b (v : Bool) : ∃ a : ℕ, a ≤ q ∧ bitEntry v = a := by
    cases v
    · exact ⟨0,Nat.zero_le _,by simp [bitEntry]⟩
    · exact ⟨1,hq,by simp [bitEntry]⟩
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · exact ⟨1,hq,by simp [core,conversionCore]⟩
  · exact b (w j)
  · exact ⟨0,Nat.zero_le _,by simp [core,conversionCore]⟩
  · exact ⟨0,Nat.zero_le _,by simp [core,conversionCore]⟩
  · exact hA i j
  · exact b (v i)
  · exact ⟨0,Nat.zero_le _,by simp [core,conversionCore]⟩
  · exact ⟨0,Nat.zero_le _,by simp [core,conversionCore]⟩
  · exact ⟨1,hq,by simp [core,conversionCore]⟩

omit [DecidableEq ι] in
public theorem core_front (A : Matrix ι ι ℝ) (w v : ι → Bool) (f : ι → ℝ)
    (hf : A *ᵥ f = signVec v) : core A w v *ᵥ front w f = fun i => bitEntry (selector v i) := by
  rw [core,front,conversionCore_action]
  funext i
  rcases i with i|(i|i)
  · simp [joinThree,selector,bitEntry,selectSum,Matrix.mulVec, dotProduct]
  · cases h : v i <;>
      norm_num [joinThree,selector, mulVec_neg,hf,signVec,Matrix.mulVec, dotProduct, bitEntry,h]
  · simp [joinThree,selector,bitEntry]

omit [DecidableEq ι] in
public theorem core_back (A : Matrix ι ι ℝ) (w v : ι → Bool) (l : ι → ℝ)
    (hl : Aᵀ *ᵥ l = signVec w) : (core A w v)ᵀ *ᵥ back v l = fun i => bitEntry (selector w i) := by
  rw [core,back,conversionCore_action_transpose]
  funext i
  rcases i with i|(i|i)
  · simp [joinThree,selector,bitEntry]
  · cases h : w i <;>
      norm_num [joinThree,selector, mulVec_neg,hl,signVec,Matrix.mulVec, dotProduct, bitEntry,h]
  · simp [joinThree,selector,bitEntry,selectSum,Matrix.mulVec, dotProduct]

end TourBorder
end Patience
