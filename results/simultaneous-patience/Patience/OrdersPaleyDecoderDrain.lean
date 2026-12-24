module
public import Patience.OrdersTensorRemainderPairCorrect

/-! # Physical banks of one existing Paley address decoder
Each bank names one stored list in the original nested configuration.
Transitions inspect and pop one real symbol in the selected bank.
The exhausted-bank transition advances a finite label only.
-/
@[expose] public section
namespace Patience.Orders.Query.PaleyDecoderDrainMachine

open Patience.Orders.FieldSearch

inductive Bank where
  | input | count | dividend | divisor | quotient | remainder | saved | packet | inputSub | originalSub | differenceSub | outputSub | work | out
deriving DecidableEq, Repr

private def bankCode : Bank → Fin 14
  | .input => 0
  | .count => 1
  | .dividend => 2
  | .divisor => 3
  | .quotient => 4
  | .remainder => 5
  | .saved => 6
  | .packet => 7
  | .inputSub => 8
  | .originalSub => 9
  | .differenceSub => 10
  | .outputSub => 11
  | .work => 12
  | .out => 13

instance : Finite Bank := Finite.of_injective bankCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [bankCode])

def Symbol : Bank → Type
  | .input => Bool
  | .count => Unit
  | .dividend => Bool
  | .divisor => Bool
  | .quotient => Bool
  | .remainder => Bool
  | .saved => Bool
  | .packet => Bool
  | .inputSub => Bool
  | .originalSub => Bool
  | .differenceSub => Bool
  | .outputSub => Bool
  | .work => K
  | .out => K

def get : (b : Bank) → PaleyAddressDecodeMachine.Config → List (Symbol b)
  | .input,c => c.input
  | .count,c => c.count
  | .dividend,c => c.div.dividend
  | .divisor,c => c.div.divisor
  | .quotient,c => c.div.quotient
  | .remainder,c => c.div.remainder
  | .saved,c => c.div.saved
  | .packet,c => c.div.packet
  | .inputSub,c => c.div.sub.input
  | .originalSub,c => c.div.sub.original
  | .differenceSub,c => c.div.sub.difference
  | .outputSub,c => c.div.sub.output
  | .work,c => c.work
  | .out,c => c.out

def set : (b : Bank) → PaleyAddressDecodeMachine.Config → List (Symbol b) → PaleyAddressDecodeMachine.Config
  | .input,c,xs => {c with input := xs}
  | .count,c,xs => {c with count := xs}
  | .dividend,c,xs => {c with div := {c.div with dividend := xs}}
  | .divisor,c,xs => {c with div := {c.div with divisor := xs}}
  | .quotient,c,xs => {c with div := {c.div with quotient := xs}}
  | .remainder,c,xs => {c with div := {c.div with remainder := xs}}
  | .saved,c,xs => {c with div := {c.div with saved := xs}}
  | .packet,c,xs => {c with div := {c.div with packet := xs}}
  | .inputSub,c,xs => {c with div := {c.div with sub := {c.div.sub with input := xs}}}
  | .originalSub,c,xs => {c with div := {c.div with sub := {c.div.sub with original := xs}}}
  | .differenceSub,c,xs => {c with div := {c.div with sub := {c.div.sub with difference := xs}}}
  | .outputSub,c,xs => {c with div := {c.div with sub := {c.div.sub with output := xs}}}
  | .work,c,xs => {c with work := xs}
  | .out,c,xs => {c with out := xs}

def next : Bank → Option Bank
  | .input => some .count
  | .count => some .dividend
  | .dividend => some .divisor
  | .divisor => some .quotient
  | .quotient => some .remainder
  | .remainder => some .saved
  | .saved => some .packet
  | .packet => some .inputSub
  | .inputSub => some .originalSub
  | .originalSub => some .differenceSub
  | .differenceSub => some .outputSub
  | .outputSub => some .work
  | .work => some .out
  | .out => none

def inventory : List Bank := [.input, .count, .dividend, .divisor, .quotient, .remainder, .saved, .packet, .inputSub, .originalSub, .differenceSub, .outputSub, .work, .out]

structure Config where
  current : Option Bank
  body : PaleyAddressDecodeMachine.Config
deriving DecidableEq, Repr

abbrev Control := Option Bank × PaleyAddressDecodeMachine.Control

def control (c : Config) : Control := ⟨c.current,PaleyAddressDecodeMachine.control c.body⟩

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

def start (body : PaleyAddressDecodeMachine.Config) : Config := ⟨some .input,body⟩

end Patience.Orders.Query.PaleyDecoderDrainMachine
