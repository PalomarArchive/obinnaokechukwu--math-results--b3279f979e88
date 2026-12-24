module
public import Patience.OrdersFieldProductGateOccupancy

/-! # Distinct local scratch owners of the existing ProductScan
This local finite wrapper names seven actual owner banks, including
the fanout copyA that lends its value to the child gate index view.
The nested gate scratch is handled by its own verified machine.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldProductScanBankMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | indexSource | indexScratch | indexCopyA | indexCopyB | remaining | scratch | out
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 7
  | .indexSource => 0
  | .indexScratch => 1
  | .indexCopyA => 2
  | .indexCopyB => 3
  | .remaining => 4
  | .scratch => 5
  | .out => 6

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .indexSource => Unit
  | .indexScratch => Unit
  | .indexCopyA => Unit
  | .indexCopyB => Unit
  | .remaining => Unit
  | .scratch => K
  | .out => Bool

def get : (b : Bank) → ProductScanMachine.Config → List (Symbol b)
  | .indexSource,c => c.index.source
  | .indexScratch,c => c.index.scratch
  | .indexCopyA,c => c.index.copyA
  | .indexCopyB,c => c.index.copyB
  | .remaining,c => c.remaining
  | .scratch,c => c.scratch
  | .out,c => c.out

def set : (b : Bank) → ProductScanMachine.Config → List (Symbol b) → ProductScanMachine.Config
  | .indexSource,c,xs => {c with index := {c.index with source := xs}}
  | .indexScratch,c,xs => {c with index := {c.index with scratch := xs}}
  | .indexCopyA,c,xs => {c with index := {c.index with copyA := xs}}
  | .indexCopyB,c,xs => {c with index := {c.index with copyB := xs}}
  | .remaining,c,xs => {c with remaining := xs}
  | .scratch,c,xs => {c with scratch := xs}
  | .out,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .indexSource => some .indexScratch
  | .indexScratch => some .indexCopyA
  | .indexCopyA => some .indexCopyB
  | .indexCopyB => some .remaining
  | .remaining => some .scratch
  | .scratch => some .out
  | .out => none

def inventory : List Bank := [.indexSource, .indexScratch, .indexCopyA, .indexCopyB, .remaining, .scratch, .out]

structure Config where
  current : Option Bank
  body : ProductScanMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × ProductScanMachine.Control

def control (c : Config) : Control := ⟨c.current,ProductScanMachine.control c.body⟩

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

def start (body : ProductScanMachine.Config) : Config := ⟨some .indexSource,body⟩

end Patience.Orders.Query.FieldProductScanBankMachine
