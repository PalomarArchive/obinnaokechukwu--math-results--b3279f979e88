module
public import Patience.OrdersOracleTranscript
public import Mathlib.Data.Nat.Sqrt

/-! # Binary numeric parameters and physical action addresses
The largest permitted tour order is obtained by an integer square root.
Actions are decoded through finite sums, one product division, and the
outer option at numeric index zero; no enumeration of actions is used. -/
@[expose] public section
namespace Patience.Orders.Query
open TourBorder TourOracle

def indexUnit : Unit ≃ Fin 1 := finOneEquiv.symm

def pinnedIndex (k : ℕ) : Pinned k ≃ Fin ((k+1)*(k+1)+(k+1)) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

def paddedIndex (k p : ℕ) : Padded k p ≃ Fin (((k+1)*(k+1)+(k+1))+p) :=
  ((pinnedIndex k).sumCongr (Equiv.refl _)).trans finSumFinEquiv

def auxIndex (k p : ℕ) : Aux (Padded k p) ≃ Fin (1+(((k+1)*(k+1)+(k+1)+p)+1)) :=
  (indexUnit.sumCongr (((paddedIndex k p).sumCongr indexUnit).trans finSumFinEquiv)).trans finSumFinEquiv

def squareSize (k p : ℕ) := (k+1)*(k+1)+(k+1)+3+p

def actionIndex (k p : ℕ) : TourAction k p ≃ Fin (squareSize k p) :=
  ((auxIndex k p).optionCongr.trans (finSuccEquiv _).symm).trans (finCongr (by unfold squareSize; omega))

def cap (T : ℕ) := (Nat.sqrt (4*(T-3)+1)-1)/2

theorem le_cap_iff {r T : ℕ} (hT : 3≤T) : r≤cap T ↔ r*r+r+3≤T := by
  have hs : 1≤Nat.sqrt (4*(T-3)+1) := Nat.le_sqrt.mpr (by omega)
  have he : r≤cap T ↔ 2*r+1≤Nat.sqrt (4*(T-3)+1) := by unfold cap; omega
  rw [he,Nat.le_sqrt]
  have := Nat.sub_add_cancel hT
  constructor <;> intro h <;> nlinarith

theorem cap_max (T : ℕ) (hT : 3≤T) :
    cap T*cap T+cap T+3≤T ∧ T<(cap T+1)*(cap T+1)+(cap T+1)+3 :=
  ⟨(le_cap_iff hT).mp (le_refl _),lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((le_cap_iff hT).mpr h))⟩

def side (A T : ℕ) := width (recipe A (cap T))
def padding (N r : ℕ) := N-(r*r+r+3)

theorem side_fits (A T : ℕ) (hT : 4≤T) (hR : 0<cap T) : side A T*side A T+side A T+3≤T :=
  (le_cap_iff (by omega)).mp (recipe_fits A (cap T) hR)

theorem exact_dimension {N T : ℕ} (A : ℕ) (hT : 4≤T) (hR : 0<cap T) (hTN : T≤N) :
    squareSize (side A T-1) (padding N (side A T))=N := by
  let r := side A T
  have hp : 0<r := width_pos _
  have hf : r*r+r+3≤N := (side_fits A T hT hR).trans hTN
  have he : r-1+1=r := by omega
  change (r-1+1)*(r-1+1)+(r-1+1)+3+(N-(r*r+r+3))=N
  rw [he]; omega

def numberedPayoff (A R q k p : ℕ) (i j : Fin (squareSize k p)) :=
  meteredPayoff A R q ((actionIndex k p).symm i) ((actionIndex k p).symm j)

theorem numberedPayoff_correct (A R q k p : ℕ) (hR : 0<R) (i j : Fin (squareSize k p)) :
    (numberedPayoff A R q k p i j).1=payoff A R q ((actionIndex k p).symm i) ((actionIndex k p).symm j) ∧
    (numberedPayoff A R q k p i j).2≤3*gateMajorant A R :=
  meteredPayoff_spec A R q hR _ _

end Patience.Orders.Query
