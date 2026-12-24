module
public import Patience.OrdersFieldRootScanOccupancy

/-! # Distinct local scratch owners of the existing square selector
The two actual selector frames own six additional banks.  The v/y
words have their storage in the existing root subtree, and each is
visited once.  The selected modulus and difference operand are not
owned by these stages.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldSquareBankMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | v | innerScratch | innerOut | y | outerScratch | outerOut
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 6
  | .v => 0
  | .innerScratch => 1
  | .innerOut => 2
  | .y => 3
  | .outerScratch => 4
  | .outerOut => 5

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .v => K
  | .innerScratch => K
  | .innerOut => Bool
  | .y => K
  | .outerScratch => K
  | .outerOut => Bool

def get : (b : Bank) → SquareOuterMachine.Config → List (Symbol b)
  | .v,c => c.inner.scan.gate.multiple.v.source
  | .innerScratch,c => c.inner.scratch
  | .innerOut,c => c.inner.out
  | .y,c => c.inner.scan.gate.y.source
  | .outerScratch,c => c.scratch
  | .outerOut,c => c.out

def set : (b : Bank) → SquareOuterMachine.Config → List (Symbol b) → SquareOuterMachine.Config
  | .v,c,xs => {c with inner := {c.inner with scan := {c.inner.scan with gate := {c.inner.scan.gate with multiple := {c.inner.scan.gate.multiple with v := {c.inner.scan.gate.multiple.v with source := xs}}}}}}
  | .innerScratch,c,xs => {c with inner := {c.inner with scratch := xs}}
  | .innerOut,c,xs => {c with inner := {c.inner with out := xs}}
  | .y,c,xs => {c with inner := {c.inner with scan := {c.inner.scan with gate := {c.inner.scan.gate with y := {c.inner.scan.gate.y with source := xs}}}}}
  | .outerScratch,c,xs => {c with scratch := xs}
  | .outerOut,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .v => some .innerScratch
  | .innerScratch => some .innerOut
  | .innerOut => some .y
  | .y => some .outerScratch
  | .outerScratch => some .outerOut
  | .outerOut => none

def inventory : List Bank := [.v, .innerScratch, .innerOut, .y, .outerScratch, .outerOut]

structure Config where
  current : Option Bank
  body : SquareOuterMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × SquareOuterMachine.Control

def control (c : Config) : Control := ⟨c.current,SquareOuterMachine.control c.body⟩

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

def start (body : SquareOuterMachine.Config) : Config := ⟨some .v,body⟩

end Patience.Orders.Query.FieldSquareBankMachine
