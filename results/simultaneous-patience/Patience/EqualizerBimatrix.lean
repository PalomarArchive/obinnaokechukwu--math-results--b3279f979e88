module
public import Patience.EqualizerBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The binary bimatrix extension
Both players maximize their own payoff. A mixed best reply is defined by an
upper bound on the payoff to every pure deviation, tight on the support. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι : Type*} [Fintype ι]
public abbrev Act (ι : Type*) := ι ⊕ Bool
@[expose] public def best {α : Type*} (p g : α → ℝ) (r : ℝ) : Prop :=
  (∀ i, g i ≤ r) ∧ ∀ i, 0<p i → g i=r

/-- Each side uses exactly its maximizing best replies, with its own payoff. -/
@[expose] public def Nash {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℝ)
    (x : α → ℝ) (y : β → ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧ ∃ r c, best x (A *ᵥ y) r ∧ best y (x ᵥ* B) c

/-- A bounded and support-tight payoff really excludes every mixed deviation. -/
public theorem best_dominates (p g : ι → ℝ) (r : ℝ) (hp : IsMixed p) (h : best p g r)
    (w : ι → ℝ) (hw : IsMixed w) : w ⬝ᵥ g ≤ p ⬝ᵥ g := by
  have eqp (i : ι) : p i*g i = p i*r := by
    rcases (hp.1 i).eq_or_lt with hz|hz
    · rw [← hz]; simp
    · rw [h.2 i hz]
  calc _ ≤ ∑ i,w i*r := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.1 i) (hw.1 i)
       _ = r := by rw [← Finset.sum_mul,hw.2,one_mul]
       _ = ∑ i,p i*r := by rw [← Finset.sum_mul,hp.2,one_mul]
       _ = _ := Finset.sum_congr rfl fun i _ => (eqp i).symm

@[expose] public noncomputable def rowPay (G : Matrix ι ι ℝ) : Matrix (Act ι) (Act ι) ℝ :=
  Matrix.of fun i j => match i,j with
    | .inl u,.inl v => G u v
    | .inr a,.inr b => if a=b then 1 else 0
    | _,_ => 0
@[expose] public noncomputable def colPay (G : Matrix ι ι ℝ) : Matrix (Act ι) (Act ι) ℝ :=
  Matrix.of fun i j => match i,j with
    | .inl u,.inl v => 1-G u v
    | .inl _,.inr false => 1
    | .inr false,.inr true => 1
    | .inr true,.inl _ => 1
    | _,_ => 0
@[expose] public def main (x : Act ι → ℝ) : ι → ℝ := fun i => x (.inl i)
@[expose] public def mass (x : Act ι → ℝ) : ℝ := ∑ i, main x i

public theorem mass_split {x : Act ι → ℝ} (hx : IsMixed x) :
    mass x+x (.inr false)+x (.inr true)=1 := by
  have hh := hx.2
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at hh
  change (∑ i,x (.inl i)) + _ + _ = _
  linarith

public theorem mass_nn {x : Act ι → ℝ} (hx : IsMixed x) : 0 ≤ mass x :=
  Finset.sum_nonneg fun i _ => hx.1 (.inl i)

public theorem pay_rows (G : Matrix ι ι ℝ) (y : Act ι → ℝ) :
    (∀ i, (rowPay G *ᵥ y) (.inl i)=(G *ᵥ main y) i) ∧
    (∀ b, (rowPay G *ᵥ y) (.inr b)=y (.inr b)) := by
  constructor
  · intro i; simp [rowPay,mulVec,dotProduct,Fintype.sum_sum_type,main]
  · intro b; cases b <;> simp [rowPay,mulVec,dotProduct,Fintype.sum_sum_type]

public theorem pay_cols (G : Matrix ι ι ℝ) (x : Act ι → ℝ) :
    (∀ j, (x ᵥ* colPay G) (.inl j)=mass x-(main x ᵥ* G) j+x (.inr true)) ∧
    (x ᵥ* colPay G) (.inr false)=mass x ∧ (x ᵥ* colPay G) (.inr true)=x (.inr false) := by
  constructor
  · intro j
    simp [colPay,vecMul,dotProduct,Fintype.sum_sum_type,mass,main,mul_sub,Finset.sum_sub_distrib]
  · constructor <;> simp [colPay,vecMul,dotProduct,Fintype.sum_sum_type,mass,main]

omit [Fintype ι] in
public theorem binary_payoffs (G : Matrix ι ι ℝ) (hg : IsPayoffGrid 1 G) :
    IsPayoffGrid 1 (rowPay G) ∧ IsPayoffGrid 1 (colPay G) := by
  have h0 : ∃ a : ℕ, a ≤ 1 ∧ (0:ℝ)=a := ⟨0,by decide,by simp⟩
  have h1 : ∃ a : ℕ, a ≤ 1 ∧ (1:ℝ)=a := ⟨1,le_rfl,by simp⟩
  constructor
  · rintro (i|b) (j|c)
    · exact hg i j
    · exact h0
    · exact h0
    · cases b <;> cases c <;> first | exact h0 | exact h1
  · rintro (i|b) (j|c)
    · obtain ⟨n,hn,he⟩ := hg i j
      have hor : n=0 ∨ n=1 := by omega
      rcases hor with rfl|rfl
      · simpa [colPay,he] using h1
      · simpa [colPay,he] using h0
    · cases c <;> first | exact h0 | exact h1
    · cases b <;> first | exact h0 | exact h1
    · cases b <;> cases c <;> first | exact h0 | exact h1

omit [Fintype ι] in
public theorem total_nonconstant (G : Matrix ι ι ℝ) :
    (rowPay G+colPay G) (.inr true) (.inr false) ≠
      (rowPay G+colPay G) (.inr false) (.inr false) := by norm_num [rowPay,colPay]

end Patience.Bimatrix
