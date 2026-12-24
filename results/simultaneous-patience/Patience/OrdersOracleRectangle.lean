module
public import Patience.OrdersOracleRate
public import Patience.EqualizerRectangular

/-! # Rectangular external integer-query interface
Beyond the shorter dimension, new rows lose with payoff zero or new
columns have payoff q exactly as in the payoff-preserving extension. -/
@[expose] public section
namespace Patience.Orders.Query
open Matrix

def rectPayoff (A m n k q i j : ℕ) : ℕ :=
  let N := min m n
  if i<N then (if j<N then squarePayoff A N k q i j else q) else 0

def squareMatrix (A N k q : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (squarePayoff A N k q i j:ℝ)

def intSquare (A N k q : ℕ) : Matrix (Fin N) (Fin N) ℕ := fun i j => squarePayoff A N k q i j

theorem rect_core (A m n k q : ℕ) (i j : Fin (min m n)) :
    rectPayoff A m n k q i j=intSquare A (min m n) k q i j := by
  simp [rectPayoff,intSquare,i.isLt,j.isLt]

theorem rect_rows (A n d k q : ℕ) (i : Fin n ⊕ Fin d) (j : Fin n) :
    (rectPayoff A (n+d) n k q (finSumFinEquiv i) j:ℝ)=extendRows (Fin d) (squareMatrix A n k q) i j := by
  cases i with
  | inl i => simp [rectPayoff,extendRows,squareMatrix,i.isLt,j.isLt]
  | inr i => simp [rectPayoff,extendRows]

theorem rect_cols (A m d k q : ℕ) (i : Fin m) (j : Fin m ⊕ Fin d) :
    (rectPayoff A m (m+d) k q i (finSumFinEquiv j):ℝ)=extendCols (Fin d) q (squareMatrix A m k q) i j := by
  cases j with
  | inl j => simp [rectPayoff,extendCols,squareMatrix,i.isLt,j.isLt]
  | inr j => simp [rectPayoff,extendCols,i.isLt]

end Patience.Orders.Query
