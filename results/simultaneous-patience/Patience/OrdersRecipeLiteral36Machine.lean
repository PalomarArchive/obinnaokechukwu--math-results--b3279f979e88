module
public import Patience.OrdersRecipeBaseFactorMachine

/-! # Emit the existing raised-stock literal 36 on physical stacks
The first three local operations read and save one actual template bit
and emit the low digit of 36. The existing finite literal scanner then
emits the residual 18 and physically restores the whole template. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLiteral36Machine

open Patience.Orders.Binary

inductive Config
  | take (template : List Bool)
  | save (b : Bool) (tail : List Bool)
  | emit (tail saved : List Bool)
  | scan (c : SpanWordTransformMachine.Config)
  | empty
deriving DecidableEq, Repr

abbrev Control := Fin 3 ⊕ (Bool ⊕ SpanWordTransformMachine.Phase)

def control : Config → Control
  | .take _ => .inl 0
  | .save b _ => .inr (.inl b)
  | .emit _ _ => .inl 1
  | .scan c => .inr (.inr c.pc)
  | .empty => .inl 2

def step : Config → Config
  | .take [] => .empty
  | .take (b::xs) => .save b xs
  | .save b xs => .emit xs [b]
  | .emit xs s => .scan ⟨.take (.literal 18),xs,s,[false],[]⟩
  | .scan c => .scan (SpanWordTransformMachine.step c)
  | .empty => .empty

def result : Config → Option (List Bool × List Bool)
  | .scan ⟨.done,xs,[],[],out⟩ => some (xs,out)
  | .empty => some ([],[])
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem scan_run (n : ℕ) (c : SpanWordTransformMachine.Config) :
    run n (.scan c)=.scan (SpanWordTransformMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def price (w : ℕ) := 7*w+3

theorem physical_nonempty (b : Bool) (xs : List Bool) :
    run (price (xs.length+1)) (.take (b::xs))=
      .scan ⟨.done,b::xs,[],[],bits (xs.length+1) 36⟩ := by
  let v : Fin 32 := 18
  let bs := bits xs.length 18
  have hs := SpanWordTransformMachine.scan (.literal v) xs [b] [false] []
  rw [SpanWordTransformMachine.word_literal] at hs
  change SpanWordTransformMachine.run (3*xs.length+1)
    ⟨.take (.literal 18),xs,[b],[false],[]⟩=
      ⟨.restore,[],xs.reverse++[b],bs.reverse++[false],[]⟩ at hs
  have hr := SpanWordTransformMachine.restore [] (xs.reverse++[b]) (bs.reverse++[false]) []
  have he := SpanWordTransformMachine.reverse (b::xs) [] (bs.reverse++[false]) []
  simp only [List.length_append,List.length_reverse,List.length_singleton,
    List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append,
    List.append_nil,bs,bits_length] at hr he
  have hc : bits (xs.length+1) 36=false::bs := rfl
  have hpr : price (xs.length+1)=3+(3*xs.length+1+(2*(xs.length+1)+1)+(2*(xs.length+1)+1)) := by
    unfold price; omega
  rw [hpr,run_add]
  change run _ (.scan ⟨.take (.literal 18),xs,[b],[false],[]⟩)=_
  rw [scan_run,hc]
  exact congrArg Config.scan (SpanWordTransformMachine.join (SpanWordTransformMachine.join hs hr) he)

theorem physical_literal36 (xs : List Bool) :
    result (run (price xs.length) (.take xs))=some (xs,bits xs.length 36) := by
  cases xs with
  | nil => rfl
  | cons b xs => rw [List.length_cons,physical_nonempty]; rfl

end Patience.Orders.Query.RecipeLiteral36Machine
