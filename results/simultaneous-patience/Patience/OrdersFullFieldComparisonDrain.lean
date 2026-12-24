module
public import Patience.OrdersPaleyOuterOccupancy

/-! # Physical comparison banks of the existing FullField machine
Only actual equality scratch, difference scratch and owned Boolean
or trit outputs are inventoried. Excludes the two borrowed equality
operands, outer-owned difference operands and every modulus/square bank.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.FullFieldComparisonDrainMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | eqSaveL | eqSaveR | eqOut | difSaveL | difSaveR | difSaveD | difOut | fieldOut
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 8
  | .eqSaveL => 0
  | .eqSaveR => 1
  | .eqOut => 2
  | .difSaveL => 3
  | .difSaveR => 4
  | .difSaveD => 5
  | .difOut => 6
  | .fieldOut => 7

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .eqSaveL => K
  | .eqSaveR => K
  | .eqOut => Bool
  | .difSaveL => K
  | .difSaveR => K
  | .difSaveD => K
  | .difOut => K
  | .fieldOut => Bool

def get : (b : Bank) → FullFieldMachine.Config → List (Symbol b)
  | .eqSaveL,c => c.eq.saveL
  | .eqSaveR,c => c.eq.saveR
  | .eqOut,c => c.eq.out
  | .difSaveL,c => c.dif.saveL
  | .difSaveR,c => c.dif.saveR
  | .difSaveD,c => c.dif.saveD
  | .difOut,c => c.dif.output
  | .fieldOut,c => c.out

def set : (b : Bank) → FullFieldMachine.Config → List (Symbol b) → FullFieldMachine.Config
  | .eqSaveL,c,xs => {c with eq := {c.eq with saveL := xs}}
  | .eqSaveR,c,xs => {c with eq := {c.eq with saveR := xs}}
  | .eqOut,c,xs => {c with eq := {c.eq with out := xs}}
  | .difSaveL,c,xs => {c with dif := {c.dif with saveL := xs}}
  | .difSaveR,c,xs => {c with dif := {c.dif with saveR := xs}}
  | .difSaveD,c,xs => {c with dif := {c.dif with saveD := xs}}
  | .difOut,c,xs => {c with dif := {c.dif with output := xs}}
  | .fieldOut,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .eqSaveL => some .eqSaveR
  | .eqSaveR => some .eqOut
  | .eqOut => some .difSaveL
  | .difSaveL => some .difSaveR
  | .difSaveR => some .difSaveD
  | .difSaveD => some .difOut
  | .difOut => some .fieldOut
  | .fieldOut => none

def inventory : List Bank := [.eqSaveL, .eqSaveR, .eqOut, .difSaveL, .difSaveR, .difSaveD, .difOut, .fieldOut]

structure Config where
  current : Option Bank
  body : FullFieldMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × FullFieldMachine.Control

def control (c : Config) : Control := ⟨c.current,FullFieldMachine.control c.body⟩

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

def start (body : FullFieldMachine.Config) : Config := ⟨some .eqSaveL,body⟩

end Patience.Orders.Query.FullFieldComparisonDrainMachine
