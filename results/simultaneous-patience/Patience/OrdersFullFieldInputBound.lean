module
public import Patience.OrdersFullFieldTM2
public import Patience.OrdersCountedModulusInputBound

/-! # Literal initial physical FullField stack capacity
The two predecoded optional trit inputs and unary degree fit a;
all other physical banks, including dormant alias slots, are empty. -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Patience.Orders.Binary CountedStackCompiler



namespace FullFieldTM2
theorem option_word_length {a : ℕ} (x : Option (Word a)) :
    ((x.map TernaryIterator.encode).getD []).length≤a := by
  cases x with
  | none => exact Nat.zero_le _
  | some w => exact (TernaryIterator.encode_length w).le

theorem initial_bound (a : ℕ) (x y : Option (Word a)) (v : Register) :
    Bounded (input (List.replicate a ()) (x.map TernaryIterator.encode)
      (y.map TernaryIterator.encode) v).stk a := by
  intro k
  cases k with
  | mdl k => exact CountedModulusTM2.initial_bound a v k
  | eq k => fin_cases k <;> exact Nat.zero_le _
  | dif k => fin_cases k <;> first | exact Nat.zero_le _ | exact option_word_length x | exact option_word_length y
  | sq k => fin_cases k <;> exact Nat.zero_le _
  | out => exact Nat.zero_le _

end FullFieldTM2
end Patience.Orders.FieldSearch
