module
public import Patience.OrdersSpanMachine
public import Patience.OrdersMultiplicationMachineInput

/-! # Physical two-rail square wiring for the actual sqrt trial
The same candidate word is needed as both direct and reverse input
to the existing schoolbook multiplier. This machine physically emits
the reverse while saving a restoration copy, then restores the source.
Both streams, not a data-dependent atomic copy, are charged. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtSquareWireMachine

open Patience.Orders.Binary

inductive Phase
  | read | save (x : Bool) | emit (x : Bool)
  | restore | put (x : Bool) | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 6 × Bool
  | .read => (0,false)
  | .save b => (1,b)
  | .emit b => (2,b)
  | .restore => (3,false)
  | .put b => (4,b)
  | .done => (5,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  src : List Bool
  saved : List Bool
  rev : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.src with
    | [] => {c with pc := .restore}
    | x::xs => {c with pc := .save x,src := xs}
  | .save x => {c with pc := .emit x,saved := x::c.saved}
  | .emit x => {c with pc := .read,rev := x::c.rev}
  | .restore =>
    match c.saved with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .put x,saved := xs}
  | .put x => {c with pc := .restore,src := x::c.src}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (xs : List Bool) : Config := ⟨.read,xs,[],[]⟩

theorem scan (xs ds rs : List Bool) :
    run (3*xs.length+1) ⟨.read,xs,ds,rs⟩=⟨.restore,[],xs.reverse++ds,xs.reverse++rs⟩ := by
  induction xs generalizing ds rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.read,xs,x::ds,x::rs⟩=_
    rw [ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
theorem restore (xs ds rs : List Bool) :
    run (2*ds.length+1) ⟨.restore,xs,ds,rs⟩=⟨.done,ds.reverse++xs,[],rs⟩ := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,show 2*(ds.length+1)+1=2+(2*ds.length+1) by omega,run_add]
    change run (2*ds.length+1) ⟨.restore,d::xs,ds,rs⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def price (w : ℕ) := 5*w+2

theorem physical_square_wires (xs : List Bool) :
    run (price xs.length) (start xs)=⟨.done,xs,[],xs.reverse⟩ := by
  have h := scan xs [] []
  have g := restore [] xs.reverse xs.reverse
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at h g
  rw [show price xs.length=3*xs.length+1+(2*xs.length+1) by unfold price; omega,run_add,start,h,g]

end Patience.Orders.Query.SqrtSquareWireMachine
