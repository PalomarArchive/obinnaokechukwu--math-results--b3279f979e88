module
public import Patience.OrdersFieldProductScanOccupancy

/-! # Distinct extra bank owners of the counted modulus selector
The nested ProductScan scratch is handled separately.  W/U/V have
one owner each inside that same subtree; all higher views share them.
The external unary selector degree and the split-row unary placeholder
are not additional banks.  The actual split degree owner is the
all-degree fanout copyA.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldModulusBankMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | w | u | v | rowWorkW | rowWorkU | rowIterWork | rowOut | splitWork | splitOut | degreeSource | degreeScratch | degreeCopyA | degreeCopyB | degreeRemaining | degreeWork | degreeOut | selectorWork | selectorOut
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 18
  | .w => 0
  | .u => 1
  | .v => 2
  | .rowWorkW => 3
  | .rowWorkU => 4
  | .rowIterWork => 5
  | .rowOut => 6
  | .splitWork => 7
  | .splitOut => 8
  | .degreeSource => 9
  | .degreeScratch => 10
  | .degreeCopyA => 11
  | .degreeCopyB => 12
  | .degreeRemaining => 13
  | .degreeWork => 14
  | .degreeOut => 15
  | .selectorWork => 16
  | .selectorOut => 17

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .w => K
  | .u => K
  | .v => K
  | .rowWorkW => K
  | .rowWorkU => K
  | .rowIterWork => K
  | .rowOut => Bool
  | .splitWork => K
  | .splitOut => Bool
  | .degreeSource => Unit
  | .degreeScratch => Unit
  | .degreeCopyA => Unit
  | .degreeCopyB => Unit
  | .degreeRemaining => Unit
  | .degreeWork => K
  | .degreeOut => Bool
  | .selectorWork => K
  | .selectorOut => Bool

def get : (b : Bank) → CountedModulusMachine.Config → List (Symbol b)
  | .w,c => c.scan.split.row.scan.gate.lookup.word
  | .u,c => c.scan.split.row.scan.gate.u.source
  | .v,c => c.scan.split.row.scan.gate.v.source
  | .rowWorkW,c => c.scan.split.row.workW
  | .rowWorkU,c => c.scan.split.row.workU
  | .rowIterWork,c => c.scan.split.row.iterWork
  | .rowOut,c => c.scan.split.row.out
  | .splitWork,c => c.scan.split.work
  | .splitOut,c => c.scan.split.out
  | .degreeSource,c => c.scan.index.source
  | .degreeScratch,c => c.scan.index.scratch
  | .degreeCopyA,c => c.scan.index.copyA
  | .degreeCopyB,c => c.scan.index.copyB
  | .degreeRemaining,c => c.scan.remaining
  | .degreeWork,c => c.scan.scratch
  | .degreeOut,c => c.scan.out
  | .selectorWork,c => c.work
  | .selectorOut,c => c.out

def set : (b : Bank) → CountedModulusMachine.Config → List (Symbol b) → CountedModulusMachine.Config
  | .w,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with scan := {c.scan.split.row.scan with gate := {c.scan.split.row.scan.gate with lookup := {c.scan.split.row.scan.gate.lookup with word := xs}}}}}}}
  | .u,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with scan := {c.scan.split.row.scan with gate := {c.scan.split.row.scan.gate with u := {c.scan.split.row.scan.gate.u with source := xs}}}}}}}
  | .v,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with scan := {c.scan.split.row.scan with gate := {c.scan.split.row.scan.gate with v := {c.scan.split.row.scan.gate.v with source := xs}}}}}}}
  | .rowWorkW,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with workW := xs}}}}
  | .rowWorkU,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with workU := xs}}}}
  | .rowIterWork,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with iterWork := xs}}}}
  | .rowOut,c,xs => {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with out := xs}}}}
  | .splitWork,c,xs => {c with scan := {c.scan with split := {c.scan.split with work := xs}}}
  | .splitOut,c,xs => {c with scan := {c.scan with split := {c.scan.split with out := xs}}}
  | .degreeSource,c,xs => {c with scan := {c.scan with index := {c.scan.index with source := xs}}}
  | .degreeScratch,c,xs => {c with scan := {c.scan with index := {c.scan.index with scratch := xs}}}
  | .degreeCopyA,c,xs => {c with scan := {c.scan with index := {c.scan.index with copyA := xs}}}
  | .degreeCopyB,c,xs => {c with scan := {c.scan with index := {c.scan.index with copyB := xs}}}
  | .degreeRemaining,c,xs => {c with scan := {c.scan with remaining := xs}}
  | .degreeWork,c,xs => {c with scan := {c.scan with scratch := xs}}
  | .degreeOut,c,xs => {c with scan := {c.scan with out := xs}}
  | .selectorWork,c,xs => {c with work := xs}
  | .selectorOut,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .w => some .u
  | .u => some .v
  | .v => some .rowWorkW
  | .rowWorkW => some .rowWorkU
  | .rowWorkU => some .rowIterWork
  | .rowIterWork => some .rowOut
  | .rowOut => some .splitWork
  | .splitWork => some .splitOut
  | .splitOut => some .degreeSource
  | .degreeSource => some .degreeScratch
  | .degreeScratch => some .degreeCopyA
  | .degreeCopyA => some .degreeCopyB
  | .degreeCopyB => some .degreeRemaining
  | .degreeRemaining => some .degreeWork
  | .degreeWork => some .degreeOut
  | .degreeOut => some .selectorWork
  | .selectorWork => some .selectorOut
  | .selectorOut => none

def inventory : List Bank := [.w, .u, .v, .rowWorkW, .rowWorkU, .rowIterWork, .rowOut, .splitWork, .splitOut, .degreeSource, .degreeScratch, .degreeCopyA, .degreeCopyB, .degreeRemaining, .degreeWork, .degreeOut, .selectorWork, .selectorOut]

structure Config where
  current : Option Bank
  body : CountedModulusMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × CountedModulusMachine.Control

def control (c : Config) : Control := ⟨c.current,CountedModulusMachine.control c.body⟩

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

def start (body : CountedModulusMachine.Config) : Config := ⟨some .w,body⟩

end Patience.Orders.Query.FieldModulusBankMachine
