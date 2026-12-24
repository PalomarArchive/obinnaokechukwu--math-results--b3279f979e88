module
public import Patience.OrdersRecipePreparedReadController

/-! # Finite receipt control for the actual standard reader.
The source Spent contains residual words, which cannot inhabit finite control.
Those words stay in the separately named physical banks; only their actual
received Boolean flags and their count are stored in the machine phase. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReceiptFlags

abbrev Spent := RecipePreparedReadController.Spent
abbrev Banked := RecipePreparedReadController.Banked

inductive Receipt | nil | once (a : Bool) | twice (a b : Bool) | thrice (a b c : Bool)
deriving DecidableEq, Repr, Fintype

def Receipt.bits : Receipt → List Bool
  | .nil => [] | .once a => [a] | .twice a b => [a,b] | .thrice a b c => [a,b,c]
def Receipt.push : Receipt → Bool → Option Receipt
  | .nil,b => some (.once b)
  | .once a,b => some (.twice a b)
  | .twice a b,c => some (.thrice a b c)
  | .thrice ..,_ => none
def Receipt.count : Receipt → Fin 4
  | .nil => 0 | .once _ => 1 | .twice .. => 2 | .thrice .. => 3
def Receipt.toSpent (p : Fin 3 → List Bool × List Bool) : Receipt → Spent
  | .nil => .nil
  | .once a => .once ⟨a,(p 0).1,(p 0).2⟩
  | .twice a b => .twice ⟨a,(p 0).1,(p 0).2⟩ ⟨b,(p 1).1,(p 1).2⟩
  | .thrice a b c => .thrice ⟨a,(p 0).1,(p 0).2⟩ ⟨b,(p 1).1,(p 1).2⟩ ⟨c,(p 2).1,(p 2).2⟩

theorem Receipt.toSpent_bits (p : Fin 3 → List Bool × List Bool) (r : Receipt) :
    (r.toSpent p).bits=r.bits := by cases r <;> rfl

theorem Receipt.count_bits (r : Receipt) : r.count.val=r.bits.length := by cases r <;> rfl

theorem Receipt.push_bits {r s : Receipt} {b : Bool} (h : r.push b=some s) :
    s.bits=r.bits++[b] := by cases r <;> cases h <;> rfl

theorem Receipt.push_exists (r : Receipt) (b : Bool) (h : r.count.val<3) :
    ∃ s,r.push b=some s := by cases r <;> first | exact ⟨_,rfl⟩ | exact False.elim (Nat.lt_irrefl 3 h)

end Patience.Orders.Query.RecipeReceiptFlags
