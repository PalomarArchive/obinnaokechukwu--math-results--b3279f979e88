module
public import Patience.OrdersPaleyAddressDecodeCorrect
public import Patience.OrdersFullFieldCorrect

/-! # Two physical binary decoders and the actual Paley field query

A unary degree stack is physically fanned out for both decoders while
retaining its original bank for fullField. The two decoded trit stacks
and original degree bank are aliased into the checked field controller.
No unbounded list moves are hidden at these handoffs. -/
@[expose] public section
namespace Patience.Orders.Query.DecodedPaleyQueryMachine

open Patience.Orders
open Patience.Orders.FieldSearch

inductive Phase where
  | prepare | left | right | launch | field | emit (b : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 8 × Bool
  | .prepare => (0,false) | .left => (1,false) | .right => (2,false)
  | .launch => (3,false) | .field => (4,false) | .emit b => (5,b)
  | .done => (6,false) | .invalid => (7,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  degree : StackFanoutMachine.Config Unit
  left : PaleyAddressDecodeMachine.Config
  right : PaleyAddressDecodeMachine.Config
  field : FullFieldMachine.Config
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × StackFanoutMachine.PC Unit × Bool × PaleyAddressDecodeMachine.Control ×
  PaleyAddressDecodeMachine.Control × FullFieldMachine.Control

def control (c : Config) : Control :=
  ⟨c.phase,c.degree.pc,c.degree.twice,PaleyAddressDecodeMachine.control c.left,
    PaleyAddressDecodeMachine.control c.right,FullFieldMachine.control c.field⟩

def decoderDone : PaleyAddressDecodeMachine.Phase → Bool
  | .done _ => true
  | _ => false

def decoderPresent : PaleyAddressDecodeMachine.Phase → Bool
  | .done b => b
  | _ => false

def decoderView (left : Bool) (c : Config) : PaleyAddressDecodeMachine.Config :=
  if left then {c.left with count := c.degree.copyA}
  else {c.right with count := c.degree.copyB}

def decoderWrite (left : Bool) (c : Config) (q : PaleyAddressDecodeMachine.Config) : Config :=
  if left then
    {c with degree := {c.degree with copyA := q.count}, left := {q with count := []}}
  else
    {c with degree := {c.degree with copyB := q.count}, right := {q with count := []}}

theorem decoder_alias (left : Bool) (c : Config) (q : PaleyAddressDecodeMachine.Config) :
    decoderView left (decoderWrite left c q)=q := by cases left <;> cases q <;> rfl

/-- The field operand and degree banks are precisely the two physical
decoder output banks and the original fanout source bank. -/
def fieldView (c : Config) : FullFieldMachine.Config :=
  { c.field with
    mdl := {c.field.mdl with degree := c.degree.source}
    dif := {c.field.dif with left := c.left.out, right := c.right.out} }

def fieldWrite (c : Config) (q : FullFieldMachine.Config) : Config :=
  { c with
    degree := {c.degree with source := q.mdl.degree}
    left := {c.left with out := q.dif.left}
    right := {c.right with out := q.dif.right}
    field := {q with
      mdl := {q.mdl with degree := []}
      dif := {q.dif with left := [], right := []}} }

theorem field_alias (c : Config) (q : FullFieldMachine.Config) :
    fieldView (fieldWrite c q)=q := by
  cases q with | mk p l r m e d s o => cases m; cases d; rfl

def step (c : Config) : Config :=
  match c.phase with
  | .prepare =>
    if c.degree.pc=.done then {c with phase := .left}
    else {c with degree := StackFanoutMachine.step c.degree}
  | .left =>
    if decoderDone c.left.phase then {c with phase := .right}
    else decoderWrite true c (PaleyAddressDecodeMachine.step (decoderView true c))
  | .right =>
    if decoderDone c.right.phase then {c with phase := .launch}
    else decoderWrite false c (PaleyAddressDecodeMachine.step (decoderView false c))
  | .launch =>
    { c with
      phase := .field
      field := {c.field with
        presentLeft := decoderPresent c.left.phase
        presentRight := decoderPresent c.right.phase} }
  | .field =>
    if c.field.phase=.done then
      match c.field.out with
      | b::_ => {c with phase := .emit b}
      | [] => {c with phase := .invalid}
    else fieldWrite c (FullFieldMachine.step (fieldView c))
  | .emit b => {c with phase := .done, out := b::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (a : List Unit) (xs ys : List Bool) : Config :=
  ⟨.prepare,StackFanoutMachine.start true a,
    PaleyAddressDecodeMachine.start xs [],PaleyAddressDecodeMachine.start ys [],
    FullFieldMachine.start [] none none,[]⟩

end Patience.Orders.Query.DecodedPaleyQueryMachine
