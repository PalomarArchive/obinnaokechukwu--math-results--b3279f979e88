module
public import Patience.OrdersRecipeBaseFactorMachine

/-! # Physical continuation stack for the literal reserveCode traversal
A single ternary-alphabet stack stores pending left multiplication
operands. Each frame consists of the reversed bits followed by an end
marker. Push and pop each pay one transition to move each individual bit
out of its old bank and another to write it in its destination. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveReturnStack

abbrev Word := List Bool
abbrev Stack := List (Option Bool)

inductive Phase
  | mark | readInput | pushBit (b : Bool) | readStack | outputBit (b : Bool) | done
deriving DecidableEq, Repr

private def code : Phase → Fin 6 × Bool
  | .mark => (0,false)
  | .readInput => (1,false)
  | .pushBit b => (2,b)
  | .readStack => (3,false)
  | .outputBit b => (4,b)
  | .done => (5,false)

instance : Finite Phase := Finite.of_injective code (by
  intro a b h
  cases a <;> cases b <;> simp_all [code,Prod.ext_iff])

structure Config where
  pc : Phase
  word : Word
  stack : Stack
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .mark => ⟨.readInput,c.word,none::c.stack⟩
  | .readInput =>
    match c.word with
    | [] => ⟨.done,[],c.stack⟩
    | b::bs => ⟨.pushBit b,bs,c.stack⟩
  | .pushBit b => ⟨.readInput,c.word,some b::c.stack⟩
  | .readStack =>
    match c.stack with
    | [] => ⟨.done,c.word,[]⟩
    | none::rs => ⟨.done,c.word,rs⟩
    | some b::rs => ⟨.outputBit b,c.word,rs⟩
  | .outputBit b => ⟨.readStack,b::c.word,c.stack⟩
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def frame (word : Word) (tail : Stack) : Stack := (word.reverse.map some)++none::tail

theorem push_bits (word : Word) (tail : Stack) :
    run (2*word.length+1) ⟨.readInput,word,tail⟩=⟨.done,[],word.reverse.map some++tail⟩ := by
  induction word generalizing tail with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.readInput,bs,some b::tail⟩=_
    rw [ih,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]

theorem pop_bits (word out : Word) (tail : Stack) :
    run (2*word.length+1) ⟨.readStack,out,word.map some++none::tail⟩=
      ⟨.done,word.reverse++out,tail⟩ := by
  induction word generalizing out with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.readStack,b::out,bs.map some++none::tail⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem physical_push (word : Word) (tail : Stack) :
    run (2*word.length+2) ⟨.mark,word,tail⟩=⟨.done,[],frame word tail⟩ := by
  rw [show 2*word.length+2=1+(2*word.length+1) by omega,run_add]
  exact push_bits word (none::tail)

theorem physical_pop (word : Word) (tail : Stack) :
    run (2*word.length+1) ⟨.readStack,[],frame word tail⟩=⟨.done,word,tail⟩ := by
  simpa only [frame,List.length_reverse,List.reverse_reverse,List.append_nil] using pop_bits word.reverse [] tail

theorem physical_push_pop (a b : Word) (tail : Stack) :
    let t := run (2*b.length+2) ⟨.mark,b,frame a tail⟩
    let q := run (2*b.length+1) ⟨.readStack,t.word,t.stack⟩
    q=⟨.done,b,frame a tail⟩ := by
  rw [physical_push]
  exact physical_pop b (frame a tail)

end Patience.Orders.Query.RecipeReserveReturnStack
