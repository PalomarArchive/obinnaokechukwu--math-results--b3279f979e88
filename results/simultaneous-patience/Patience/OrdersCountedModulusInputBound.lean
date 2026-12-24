module
public import Patience.OrdersCountedModulusTM2

/-! Physical initial bound for actual counted modulus input. All
stored nested work banks start empty, including dormant aliases. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.CountedModulusTM2
open Patience.Orders.Binary CountedStackCompiler

theorem initial_bound (a : ℕ) (v : Register) :
    Bounded (active (CountedModulusMachine.start (List.replicate a ())) v).stk a := by
  intro k
  fin_cases k <;> first | exact Nat.zero_le _ | exact (List.length_replicate ..).le

end Patience.Orders.FieldSearch.CountedModulusTM2
