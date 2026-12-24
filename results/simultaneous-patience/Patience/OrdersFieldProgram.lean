module
public import Patience.OrdersFieldOracle

/-! # Explicit bounded scans for modulus selection
Unlike the abstract finite universal quantifiers in the correctness lemma,
these programs enumerate only ternary coefficient words and their degree
splits. A full traversal (including after failure) is a valid upper budget
for the short-circuit evaluation. -/
@[expose] public section
namespace Patience.Orders.FieldSearch

def splitTest {a : ℕ} (w : Word a) (d : Fin a) : Bool :=
  if d.val=0 then true else
  (words d.val).all fun u => (words (a-d.val)).all fun v => !(isProduct w u v)

def factorTest {a : ℕ} (w : Word a) : Bool := (List.finRange a).all (splitTest w)

theorem factorTest_eq {a : ℕ} (w : Word a) : factorTest w=accept w := by
  apply Bool.eq_iff_iff.mpr
  simp only [factorTest,accept,List.all_eq_true,decide_eq_true_eq,List.mem_finRange,forall_const]
  constructor
  · intro h d hd u v
    have hm := h d
    simp [splitTest,hd,List.all_eq_true,words_mem] at hm
    exact hm u v
  · intro h d
    by_cases hz : d.val=0
    · simp [splitTest,hz]
    · simp [splitTest,hz,List.all_eq_true,h d hz]

def scanModulus (a : ℕ) := (words a).find? factorTest

theorem scanModulus_eq (a : ℕ) : scanModulus a=findModulus a := by
  simp only [scanModulus,findModulus,funext factorTest_eq]

def scanBit (a : ℕ) (x y : Option (Word a)) : Bool :=
  match scanModulus a with
  | none => true
  | some m => tableBit m x y

theorem scanBit_eq (a : ℕ) (x y) : scanBit a x y=computedBit a x y := by
  unfold scanBit computedBit; rw [scanModulus_eq]; cases findModulus a <;> rfl

/-- Number of factor pairs visited by one fully expanded modulus test,
including the harmless degree-zero entry in this majorant. -/
def pairSites (a : ℕ) : ℕ :=
  ((List.finRange a).map fun d => (words d.val).length * (words (a-d.val)).length).sum

theorem pairSites_eq (a : ℕ) : pairSites a=a*3^a := by
  unfold pairSites
  have h (d : Fin a) : (words d.val).length*(words (a-d.val)).length=3^a := by
    rw [words_length,words_length,←pow_add,Nat.add_sub_of_le d.isLt.le]
  simp [h]

/-- Across all choices of the modulus there are at most a Q² tested
factorizations, not Q^a. -/
theorem modulus_pair_sites (a : ℕ) : (words a).length*pairSites a=a*(3^a)^2 := by
  rw [words_length,pairSites_eq]; ring

theorem square_pair_sites (a : ℕ) : (words a).length*(words a).length=(3^a)^2 := by
  rw [words_length]; ring

end Patience.Orders.FieldSearch
