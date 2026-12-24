module
public import Patience.OrdersStoredConvolutionFrame

/-! # Physical quotient witness coefficient site
The machine reads y, m, v and x on canonical banks. It copies y to
supply both actual lower y operands. The same original unary index
is retained by both stored convolution calls and subsequently consumed
by the restoring lower x lookup. It then runs the source rail add and
equality on the three emitted trits. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootGateMachine

open Patience.Orders
open StoredConvolutionFrame

inductive Phase where
  | copyY | convolution (square : Bool) | lookup | loadSquare
  | loadMultiple (s : K) | loadTarget (s m : K) | emit (b : Bool) | done | mismatch
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 9 × K × K × Bool
  | .copyY => (0,0,0,false)
  | .convolution b => (1,0,0,b)
  | .lookup => (2,0,0,false)
  | .loadSquare => (3,0,0,false)
  | .loadMultiple s => (4,s,0,false)
  | .loadTarget s m => (5,s,m,false)
  | .emit b => (6,0,0,b)
  | .done => (7,0,0,false)
  | .mismatch => (8,0,0,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  y : StackFanoutMachine.Config K
  index : List Unit
  square : ProductGateMachine.Config
  multiple : ProductGateMachine.Config
  lookup : TernaryLookupMachine.Config
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × StackFanoutMachine.PC K × Bool × ProductGateMachine.Control ×
  ProductGateMachine.Control × TernaryLookupMachine.Control

def control (c : Config) : Control :=
  ⟨c.phase,c.y.pc,c.y.twice,ProductGateMachine.control c.square,
    ProductGateMachine.control c.multiple,c.lookup.pc⟩

/-- The input y banks and unary index are aliases, not copied lists.
Trit originals m and v reside directly in the second call's banks. -/
def convView (square : Bool) (c : Config) : ProductGateMachine.Config :=
  if square then
    { c.square with
      u := {c.square.u with source := c.y.source}
      v := {c.square.v with source := c.y.copyA}
      index := {c.square.index with source := c.index} }
  else {c.multiple with index := {c.multiple.index with source := c.index}}

def convWrite (square : Bool) (c : Config) (g : ProductGateMachine.Config) : Config :=
  if square then
    { c with
      y := {c.y with source := g.u.source, copyA := g.v.source}
      index := g.index.source
      square := { g with
        u := {g.u with source := []}
        v := {g.v with source := []}
        index := {g.index with source := []} } }
  else
    { c with
      index := g.index.source
      multiple := {g with index := {g.index with source := []}} }

theorem convolution_alias (square : Bool) (c : Config) (g : ProductGateMachine.Config) :
    convView square (convWrite square c g)=g := by
  cases square <;> cases g with
  | mk p u v i cv l o => cases u; cases v; cases i; rfl

def lookupView (c : Config) : TernaryLookupMachine.Config := {c.lookup with index := c.index}

def lookupWrite (c : Config) (g : TernaryLookupMachine.Config) : Config :=
  {c with index := g.index, lookup := {g with index := []}}

theorem lookup_alias (c : Config) (g : TernaryLookupMachine.Config) :
    lookupView (lookupWrite c g)=g := by cases g; rfl

def step (c : Config) : Config :=
  match c.phase with
  | .copyY =>
    if c.y.pc=.done then {c with phase := .convolution true}
    else {c with y := StackFanoutMachine.step c.y}
  | .convolution s =>
    let g := convView s c
    if handoff g then {c with phase := if s then .convolution false else .lookup}
    else convWrite s c (ProductGateMachine.step g)
  | .lookup =>
    if c.lookup.pc=.done then {c with phase := .loadSquare}
    else lookupWrite c (TernaryLookupMachine.step (lookupView c))
  | .loadSquare =>
    match c.square.conv.output with
    | [] => {c with phase := .mismatch}
    | s::ss => {c with phase := .loadMultiple s, square := {c.square with conv := {c.square.conv with output := ss}}}
  | .loadMultiple s =>
    match c.multiple.conv.output with
    | [] => {c with phase := .mismatch}
    | m::ms =>
      {c with phase := .loadTarget s m, multiple := {c.multiple with conv := {c.multiple.conv with output := ms}}}
  | .loadTarget s m =>
    match c.lookup.output with
    | [] => {c with phase := .mismatch}
    | x::xs =>
      let d := Gates.decode (Gates.run Gates.add x m)
      {c with phase := .emit (Gates.eval (Gates.wire s d) Gates.eq), lookup := {c.lookup with output := xs}}
  | .emit b => {c with phase := .done, out := b::c.out}
  | .done | .mismatch => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (m x y v : List K) (index : List Unit) : Config :=
  ⟨.copyY,StackFanoutMachine.start false y,index,
    callStart false false [] [] [] [],callStart true false [] m v [],
    TernaryLookupMachine.start false x [],[]⟩

end Patience.Orders.FieldSearch.RootGateMachine
