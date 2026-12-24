module
public import Patience.OrdersBinaryTernary
public import Patience.OrdersDivisionMachineInput
public import Patience.OrdersTernaryIteratorWords

/-! # Physical binaryDecode on prevalidated fixed-width addresses

Raw address bits are little-endian; the count a is supplied unary.
The ripple predecessor is finSuccEquiv, with borrow-out selecting the
distinguished infinity. In the positive case the exact checked bit-stack
division is invoked once per coefficient, with an actual physical
encoded divisor 3. Quotient reversal feeds the next divide; the
remainder's low bits supply one trit. -/
@[expose] public section
namespace Patience.Orders.Query.PaleyAddressDecodeMachine

open Patience.Orders.Binary
open Patience.Orders.FieldSearch

inductive Phase where
  | pred (borrow : Bool) | savePred (borrow digit : Bool) | pad (borrow : Bool)
  | removePad | oneHigh | oneLow
  | clearInfDividend | clearInfDivisor | clearInfCount
  | next | divide | low | high (lo : Bool) | clearRem (digit : K) | pushTrit (digit : K)
  | reverseQ | putQ (b : Bool) | reverseOut | putOut (digit : K)
  | done (present : Bool) | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 21 × Bool × Bool × K
  | .pred b => (0,b,false,0)
  | .savePred b d => (1,b,d,0)
  | .pad b => (2,b,false,0)
  | .removePad => (3,false,false,0)
  | .oneHigh => (4,false,false,0)
  | .oneLow => (5,false,false,0)
  | .clearInfDividend => (6,false,false,0)
  | .clearInfDivisor => (7,false,false,0)
  | .clearInfCount => (8,false,false,0)
  | .next => (9,false,false,0)
  | .divide => (10,false,false,0)
  | .low => (11,false,false,0)
  | .high b => (12,b,false,0)
  | .clearRem d => (13,false,false,d)
  | .pushTrit d => (14,false,false,d)
  | .reverseQ => (15,false,false,0)
  | .putQ b => (16,b,false,0)
  | .reverseOut => (17,false,false,0)
  | .putOut d => (18,false,false,d)
  | .done b => (19,b,false,0)
  | .invalid => (20,false,false,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  input : List Bool
  count : List Unit
  div : DivisionMachine.Config
  work : List K
  out : List K
deriving DecidableEq, Repr

abbrev Control := Phase × DivisionMachine.Phase × ConditionalMachine.Control

def control (c : Config) : Control := ⟨c.phase,c.div.pc,c.div.sub.pc⟩

def step (c : Config) : Config :=
  match c.phase with
  | .pred b =>
    match c.input with
    | [] => {c with phase := if b then .clearInfDividend else .removePad}
    | x::xs =>
      let d := cell x false b
      {c with phase := .savePred d.2 d.1, input := xs}
  | .savePred b d =>
    {c with phase := .pad b, div := {c.div with dividend := d::c.div.dividend}}
  | .pad b =>
    {c with phase := .pred b, div := {c.div with divisor := false::c.div.divisor}}
  | .removePad =>
    match c.div.divisor with
    | [] => {c with phase := .invalid}
    | _::xs => {c with phase := .oneHigh, div := {c.div with divisor := xs}}
  | .oneHigh => {c with phase := .oneLow, div := {c.div with divisor := true::c.div.divisor}}
  | .oneLow => {c with phase := .next, div := {c.div with divisor := true::c.div.divisor}}
  | .clearInfDividend =>
    match c.div.dividend with
    | [] => {c with phase := .clearInfDivisor}
    | _::xs => {c with div := {c.div with dividend := xs}}
  | .clearInfDivisor =>
    match c.div.divisor with
    | [] => {c with phase := .clearInfCount}
    | _::xs => {c with div := {c.div with divisor := xs}}
  | .clearInfCount =>
    match c.count with
    | [] => {c with phase := .done false}
    | _::xs => {c with count := xs}
  | .next =>
    match c.count with
    | [] => {c with phase := .reverseOut}
    | _::xs => {c with phase := .divide, count := xs}
  | .divide =>
    if c.div.pc=.done then {c with phase := .low}
    else {c with div := DivisionMachine.step c.div}
  | .low =>
    match c.div.remainder with
    | [] => {c with phase := .invalid}
    | b::xs => {c with phase := .high b, div := {c.div with remainder := xs}}
  | .high lo =>
    match c.div.remainder with
    | [] => {c with phase := .invalid}
    | hi::xs =>
      { c with
        phase := if hi && lo then .invalid else .clearRem (if hi then 2 else if lo then 1 else 0)
        div := {c.div with remainder := xs} }
  | .clearRem d =>
    match c.div.remainder with
    | [] => {c with phase := .pushTrit d}
    | _::xs => {c with div := {c.div with remainder := xs}}
  | .pushTrit d => {c with phase := .reverseQ, work := d::c.work}
  | .reverseQ =>
    match c.div.quotient with
    | [] => {c with phase := .next, div := {c.div with pc := .initRead}}
    | x::xs => {c with phase := .putQ x, div := {c.div with quotient := xs}}
  | .putQ x => {c with phase := .reverseQ, div := {c.div with dividend := x::c.div.dividend}}
  | .reverseOut =>
    match c.work with
    | [] => {c with phase := .done true}
    | d::ds => {c with phase := .putOut d, work := ds}
  | .putOut d => {c with phase := .reverseOut, out := d::c.out}
  | .done _ | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (input : List Bool) (count : List Unit) : Config :=
  ⟨.pred true,input,count,DivisionMachine.start [] [],[],[]⟩

def ready (dividend divisor : List Bool) (count : List Unit) (work out : List K) : Config :=
  ⟨.next,[],count,DivisionMachine.start dividend divisor,work,out⟩

def result (c : Config) : Option (List K) :=
  match c.phase with
  | .done true => some c.out
  | _ => none

end Patience.Orders.Query.PaleyAddressDecodeMachine
