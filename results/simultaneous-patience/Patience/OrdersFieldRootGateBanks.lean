module
public import Patience.OrdersFieldProductGateOccupancy

/-! # Distinct local scratch owners of the existing RootGate
This wrapper names only six locally owned scratch/result banks. The
two actual child ProductGate scratch frames are handled separately
by their verified 17-bank machine. Borrowed inputs stay untouched.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldRootGateBankMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | yScratch | yCopyA | yCopyB | lookupWork | lookupOut | out
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 6
  | .yScratch => 0
  | .yCopyA => 1
  | .yCopyB => 2
  | .lookupWork => 3
  | .lookupOut => 4
  | .out => 5

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .yScratch => K
  | .yCopyA => K
  | .yCopyB => K
  | .lookupWork => K
  | .lookupOut => K
  | .out => Bool

def get : (b : Bank) → RootGateMachine.Config → List (Symbol b)
  | .yScratch,c => c.y.scratch
  | .yCopyA,c => c.y.copyA
  | .yCopyB,c => c.y.copyB
  | .lookupWork,c => c.lookup.work
  | .lookupOut,c => c.lookup.output
  | .out,c => c.out

def set : (b : Bank) → RootGateMachine.Config → List (Symbol b) → RootGateMachine.Config
  | .yScratch,c,xs => {c with y := {c.y with scratch := xs}}
  | .yCopyA,c,xs => {c with y := {c.y with copyA := xs}}
  | .yCopyB,c,xs => {c with y := {c.y with copyB := xs}}
  | .lookupWork,c,xs => {c with lookup := {c.lookup with work := xs}}
  | .lookupOut,c,xs => {c with lookup := {c.lookup with output := xs}}
  | .out,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .yScratch => some .yCopyA
  | .yCopyA => some .yCopyB
  | .yCopyB => some .lookupWork
  | .lookupWork => some .lookupOut
  | .lookupOut => some .out
  | .out => none

def inventory : List Bank := [.yScratch, .yCopyA, .yCopyB, .lookupWork, .lookupOut, .out]

structure Config where
  current : Option Bank
  body : RootGateMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × RootGateMachine.Control

def control (c : Config) : Control := ⟨c.current,RootGateMachine.control c.body⟩

def step (c : Config) : Config :=
  match c.current with
  | none => c
  | some b =>
    match get b c.body with
    | [] => {c with current := next b}
    | _::xs => {c with body := set b c.body xs}

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (body : RootGateMachine.Config) : Config := ⟨some .yScratch,body⟩

end Patience.Orders.Query.FieldRootGateBankMachine
