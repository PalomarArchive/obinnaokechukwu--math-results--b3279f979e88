module
public import Patience.OrdersFieldSquare

/-! # The actual Paley table from bounded ternary word queries
The finite list search and square test are executable. A field equivalence
is used to verify the computed entries, never in the evaluator. -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Polynomial Matrix

def tableBit {a : ℕ} (m : Word a) : Option (Word a) → Option (Word a) → Bool
  | some x,some y => if x=y then false else squareBit m (x-y)
  | _,_ => true

def wordTable {a : ℕ} (m : Word a) : Matrix (Option (Word a)) (Option (Word a)) ℤ :=
  fun x y => if tableBit m x y then 1 else -1

def computedBit (a : ℕ) (x y : Option (Word a)) : Bool :=
  match findModulus a with
  | none => true
  | some m => tableBit m x y

theorem wordTable_eq {a : ℕ} (ha : 0<a) (m : Word a) [Fact (Irreducible (poly m).val)]
    [Fintype (AdjoinRoot (poly m).val)] [DecidableEq (AdjoinRoot (poly m).val)] :
    wordTable m = (paley (F:=AdjoinRoot (poly m).val)).submatrix (Option.map (liftWord m)) (Option.map (liftWord m)) := by
  ext x y
  rcases x with _|x <;> rcases y with _|y <;> try rfl
  by_cases h : x=y
  · subst y; simp [wordTable,tableBit,paley,reduced]
  · have hn : liftWord m x ≠ liftWord m y := fun he => h ((lift_bijective m).injective he)
    have hs : squareBit m (x-y)=true ↔
        quadraticChar (AdjoinRoot (poly m).val) (liftWord m x-liftWord m y)=1 := by
      rw [squareBit_correct ha,lift_sub,quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hn)]
    by_cases he : squareBit m (x-y)=true
    · simp [wordTable,tableBit,paley,reduced,h,hn,he,hs.mp he]
    · have hq := (quadraticChar_eq_neg_one_iff_not_one (sub_ne_zero.mpr hn)).mpr (he ∘ hs.mpr)
      simp [wordTable,tableBit,paley,reduced,h,hn,he,hq]

/-- The computed order 3^(2j+1)+1 table is actually orthogonal. Its
distinguished first row and column are separately normalized below. -/
theorem computed_orthogonal (j : ℕ) :
    let a := 2*j+1
    let H : Matrix (Option (Word a)) (Option (Word a)) ℤ := fun x y => if computedBit a x y then 1 else -1
    Hᵀ*H=(3^a+1 : ℤ) • 1 := by
  intro a H
  have ha : 0<a := Nat.succ_pos _
  obtain ⟨m,he,hi⟩ := findModulus_spec ha
  let F := AdjoinRoot (poly m).val
  let _ : Fact (Irreducible (poly m).val) := ⟨hi⟩
  let e := Equiv.ofBijective (liftWord m) (lift_bijective m)
  let _ : Fintype F := Fintype.ofEquiv (Word a) e
  classical
  have hc : Fintype.card F = 3^a := (Fintype.card_congr e).symm.trans (word_count a)
  have : CharP F 3 := charP_of_injective_ringHom (algebraMap K F).injective 3
  have hmod : 3^a%4=3 := by dsimp only [a]; rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.2 (by simp [FiniteField.isSquare_neg_one_iff,hc,hmod])
  have hH : H = (paley (F:=F)).submatrix e.optionCongr e.optionCongr := by
    change H = (paley (F:=F)).submatrix (Option.map (liftWord m)) (Option.map (liftWord m))
    rw [←wordTable_eq ha m]
    ext x y; simp [H,computedBit,he,wordTable]
  rw [hH,transpose_submatrix,submatrix_mul_equiv,paley_orthogonal (by rw [ringChar.eq F 3]; decide) hneg]
  rw [show Fintype.card (Option F) = 3^a+1 by simp [hc]]
  rw [show (((3^a+1:ℕ):ℤ)) = (3^a+1:ℤ) by push_cast; rfl]
  change (3^a+1:ℤ) • (1 : Matrix (Option F) (Option F) ℤ).submatrix e.optionCongr e.optionCongr = _
  rw [Matrix.submatrix_one_equiv]

theorem computed_axes (a : ℕ) (x : Option (Word a)) :
    computedBit a none x = true ∧ computedBit a x none=true := by
  unfold computedBit
  cases findModulus a <;> cases x <;> exact ⟨rfl,rfl⟩

end Patience.Orders.FieldSearch
