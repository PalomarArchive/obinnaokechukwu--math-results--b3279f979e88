module
public import Patience.OrdersFullFieldComparisonOccupancy

/-! # Physical scratch owners of the existing ProductGate machine
The machine drains gate scratch and outputs only. It preserves the
four externally aliased/persistent operand/index sources even when
they are stored by an enclosing caller. It never walks convolution
word/count or lookup index placeholders as physical owners.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldProductGateDrainMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | uScratch | uCopya | uCopyb | vScratch | vCopya | vCopyb | indexScratch | indexCopya | indexCopyb | leftBack | leftForward | rightBack | rightForward | convOut | lookupWork | lookupOut | gateOut
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 17
  | .uScratch => 0
  | .uCopya => 1
  | .uCopyb => 2
  | .vScratch => 3
  | .vCopya => 4
  | .vCopyb => 5
  | .indexScratch => 6
  | .indexCopya => 7
  | .indexCopyb => 8
  | .leftBack => 9
  | .leftForward => 10
  | .rightBack => 11
  | .rightForward => 12
  | .convOut => 13
  | .lookupWork => 14
  | .lookupOut => 15
  | .gateOut => 16

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .uScratch => K
  | .uCopya => K
  | .uCopyb => K
  | .vScratch => K
  | .vCopya => K
  | .vCopyb => K
  | .indexScratch => Unit
  | .indexCopya => Unit
  | .indexCopyb => Unit
  | .leftBack => K
  | .leftForward => K
  | .rightBack => K
  | .rightForward => K
  | .convOut => K
  | .lookupWork => K
  | .lookupOut => K
  | .gateOut => Bool

def get : (b : Bank) → ProductGateMachine.Config → List (Symbol b)
  | .uScratch,c => c.u.scratch
  | .uCopya,c => c.u.copyA
  | .uCopyb,c => c.u.copyB
  | .vScratch,c => c.v.scratch
  | .vCopya,c => c.v.copyA
  | .vCopyb,c => c.v.copyB
  | .indexScratch,c => c.index.scratch
  | .indexCopya,c => c.index.copyA
  | .indexCopyb,c => c.index.copyB
  | .leftBack,c => c.conv.left.backward
  | .leftForward,c => c.conv.left.forward
  | .rightBack,c => c.conv.right.backward
  | .rightForward,c => c.conv.right.forward
  | .convOut,c => c.conv.output
  | .lookupWork,c => c.lookup.work
  | .lookupOut,c => c.lookup.output
  | .gateOut,c => c.out

def set : (b : Bank) → ProductGateMachine.Config → List (Symbol b) → ProductGateMachine.Config
  | .uScratch,c,xs => {c with u := {c.u with scratch := xs}}
  | .uCopya,c,xs => {c with u := {c.u with copyA := xs}}
  | .uCopyb,c,xs => {c with u := {c.u with copyB := xs}}
  | .vScratch,c,xs => {c with v := {c.v with scratch := xs}}
  | .vCopya,c,xs => {c with v := {c.v with copyA := xs}}
  | .vCopyb,c,xs => {c with v := {c.v with copyB := xs}}
  | .indexScratch,c,xs => {c with index := {c.index with scratch := xs}}
  | .indexCopya,c,xs => {c with index := {c.index with copyA := xs}}
  | .indexCopyb,c,xs => {c with index := {c.index with copyB := xs}}
  | .leftBack,c,xs => {c with conv := {c.conv with left := {c.conv.left with backward := xs}}}
  | .leftForward,c,xs => {c with conv := {c.conv with left := {c.conv.left with forward := xs}}}
  | .rightBack,c,xs => {c with conv := {c.conv with right := {c.conv.right with backward := xs}}}
  | .rightForward,c,xs => {c with conv := {c.conv with right := {c.conv.right with forward := xs}}}
  | .convOut,c,xs => {c with conv := {c.conv with output := xs}}
  | .lookupWork,c,xs => {c with lookup := {c.lookup with work := xs}}
  | .lookupOut,c,xs => {c with lookup := {c.lookup with output := xs}}
  | .gateOut,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .uScratch => some .uCopya
  | .uCopya => some .uCopyb
  | .uCopyb => some .vScratch
  | .vScratch => some .vCopya
  | .vCopya => some .vCopyb
  | .vCopyb => some .indexScratch
  | .indexScratch => some .indexCopya
  | .indexCopya => some .indexCopyb
  | .indexCopyb => some .leftBack
  | .leftBack => some .leftForward
  | .leftForward => some .rightBack
  | .rightBack => some .rightForward
  | .rightForward => some .convOut
  | .convOut => some .lookupWork
  | .lookupWork => some .lookupOut
  | .lookupOut => some .gateOut
  | .gateOut => none

def inventory : List Bank := [.uScratch, .uCopya, .uCopyb, .vScratch, .vCopya, .vCopyb, .indexScratch, .indexCopya, .indexCopyb, .leftBack, .leftForward, .rightBack, .rightForward, .convOut, .lookupWork, .lookupOut, .gateOut]

structure Config where
  current : Option Bank
  body : ProductGateMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × ProductGateMachine.Control

def control (c : Config) : Control := ⟨c.current,ProductGateMachine.control c.body⟩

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

def start (body : ProductGateMachine.Config) : Config := ⟨some .uScratch,body⟩

end Patience.Orders.Query.FieldProductGateDrainMachine
