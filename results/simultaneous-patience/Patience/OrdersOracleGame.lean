module
public import Patience.OrdersOracleRecipe
public import Patience.TourOracleTrace

/-! # Concrete Boolean tensor evaluator for every physical payoff
The finite-modulus search, tensor factorization and Euler address are all
used in the code. Abstract existence of a Hadamard matrix is not an input. -/
@[expose] public section
namespace Patience.Orders.Query
open Matrix TourOracle TourBorder Tour

def slot (fs : List Factor) (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  fun i j => sign (oracle fs i j)

theorem slot_hadamard (fs : List Factor) {k : ℕ} (hw : width fs=k+1) : (slot fs k).IsHadamard := by
  let e := finCongr hw
  let H : Matrix (Fin (width fs)) (Fin (width fs)) ℤ := fun i j => sign (tensor fs i j)
  have he : slot fs k=H.reindex e e := by
    ext i j; exact congrArg sign (oracle_on fs (e.symm i) (e.symm j))
  rw [he]; exact (tensor_good fs).reindex e e

theorem real_slot (fs : List Factor) (k) : asTable k (oracle fs)=(slot fs k).map (Int.castRingHom ℝ) := by
  ext i j; change asSign (oracle fs i j) = ((sign (oracle fs i j):ℤ):ℝ)
  cases oracle fs i j <;> simp [asSign,sign]

theorem recipe_gram (fs : List Factor) {k : ℕ} (hw : width fs=k+1) :
    (asTable k (oracle fs))ᵀ*(asTable k (oracle fs))=((k+1:ℕ):ℝ) • 1 := by
  let K := slot fs k
  have hh := slot_hadamard fs hw
  have ht : Kᵀ*K=((k+1:ℕ):ℤ) • 1 := by simpa [K] using hh.conjTranspose_mul
  rw [real_slot]
  change Kᵀ.map (Int.castRingHom ℝ) * K.map (Int.castRingHom ℝ) = _
  rw [← Matrix.map_mul,ht]
  ext i l
  by_cases h : i=l <;> simp [h,Matrix.natCast_apply]

theorem recipe_axes (fs : List Factor) {k : ℕ} (hw : width fs=k+1) :
    (∀ i,asTable k (oracle fs) i 0=1) ∧ (∀ j,asTable k (oracle fs) 0 j=1) := by
  let e := (finCongr hw).symm
  have h (i j : Fin (k+1)) (hz : i.val=0 ∨ j.val=0) : asTable k (oracle fs) i j=1 := by
    have he : oracle fs i j=true := (oracle_on fs (e i) (e j)).trans (tensor_axes fs _ _ hz)
    simp [asTable,asSign,he]
  exact ⟨fun i => h i 0 (Or.inr rfl),fun j => h 0 j (Or.inl rfl)⟩

def payoff (A R q : ℕ) {k p : ℕ} (x y : TourAction k p) : ℕ :=
  entry (oracle (recipe A R)) q x y

theorem payoff_correct (A R : ℕ) {k p q : ℕ} (hw : width (recipe A R)=k+1)
    (hk : 2≤k) (hq : 0<q) (x y : TourAction k p) :
    let B := oracle (recipe A R)
    game q (padded (asTable k B) (recipe_gram _ hw) q p)
      (leftBits k p) (rightBits hk (asTable k B) p) x y = (payoff A R q x y : ℝ) :=
  entry_real hk _ (recipe_gram _ hw) (recipe_axes _ hw).1 q hq x y

end Patience.Orders.Query
