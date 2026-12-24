module
public import Patience.OrdersProductGateFrame

/-! # Exhaustive physical product coefficient scan

Three canonical words remain on their original banks between calls. A
persistent unary index is copied before each gate call. An independent
remaining-count bank is built by physically scanning/restoring the
target and adding its leading coefficient. Each site's unused factor
copy suffixes are drained from their actual banks. A false result never
skips a site: it only updates the one-bit AND accumulator. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductScanMachine

open Patience.Orders

inductive Phase where
  | init | initSave (x : K) | initMark | initLeading | restore | replace (x : K)
  | next | copyIndex | gate | drainLeft | drainRight | advance | emit | done | mismatch
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 15 × K
  | .init => (0,0)
  | .initSave x => (1,x)
  | .initMark => (2,0)
  | .initLeading => (3,0)
  | .restore => (4,0)
  | .replace x => (5,x)
  | .next => (6,0)
  | .copyIndex => (7,0)
  | .gate => (8,0)
  | .drainLeft => (9,0)
  | .drainRight => (10,0)
  | .advance => (11,0)
  | .emit => (12,0)
  | .done => (13,0)
  | .mismatch => (14,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  index : StackFanoutMachine.Config Unit
  remaining : List Unit
  scratch : List K
  gate : ProductGateMachine.Config
  acc : Bool
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × StackFanoutMachine.PC Unit × Bool × ProductGateMachine.Control × Bool

def control (c : Config) : Control :=
  ⟨c.phase,c.index.pc,c.index.twice,ProductGateMachine.control c.gate,c.acc⟩

def gateView (c : Config) : ProductGateMachine.Config :=
  {c.gate with index := {c.gate.index with source := c.index.copyA}}

def gateWrite (c : Config) (g : ProductGateMachine.Config) : Config :=
  { c with
    index := {c.index with copyA := g.index.source}
    gate := {g with index := {g.index with source := []}} }

theorem gate_alias (c : Config) (g : ProductGateMachine.Config) :
    gateView (gateWrite c g)=g := by cases g with | mk p u v i cv l o => cases i; rfl

/-- Only control metadata is restarted. No stack is dropped, created,
or moved by this reset: previous scratch is explicitly drained or proved
empty at the preceding site's terminal state. -/
def restart (g : ProductGateMachine.Config) : ProductGateMachine.Config :=
  { g with
    phase := .copyLeft
    u := {g.u with pc := .scan}
    v := {g.v with pc := .scan}
    index := {g.index with pc := .scan}
    conv := {g.conv with
      stage := .buildLeft
      left := {g.conv.left with pc := .seek true true}
      right := {g.conv.right with pc := .seek true false}
      acc := .left 0}
    lookup := {g.lookup with pc := .seek true} }

def step (c : Config) : Config :=
  match c.phase with
  | .init =>
    match c.gate.lookup.word with
    | x::xs => {c with phase := .initSave x, gate := {c.gate with lookup := {c.gate.lookup with word := xs}}}
    | [] => {c with phase := .initLeading}
  | .initSave x => {c with phase := .initMark, scratch := x::c.scratch}
  | .initMark => {c with phase := .init, remaining := ()::c.remaining}
  | .initLeading => {c with phase := .restore, remaining := ()::c.remaining}
  | .restore =>
    match c.scratch with
    | x::xs => {c with phase := .replace x, scratch := xs}
    | [] => {c with phase := .next}
  | .replace x =>
    {c with phase := .restore, gate := {c.gate with lookup := {c.gate.lookup with word := x::c.gate.lookup.word}}}
  | .next =>
    match c.remaining with
    | [] => {c with phase := .emit}
    | _::xs => {c with phase := .copyIndex, remaining := xs}
  | .copyIndex =>
    if c.index.pc=.done then {c with phase := .gate}
    else {c with index := StackFanoutMachine.step c.index}
  | .gate =>
    if c.gate.phase=.done then
      match c.gate.out with
      | [] => {c with phase := .mismatch}
      | b::bs => {c with phase := .drainLeft, acc := c.acc && b, gate := {c.gate with out := bs}}
    else gateWrite c (ProductGateMachine.step (gateView c))
  | .drainLeft =>
    match c.gate.u.copyA with
    | [] => {c with phase := .drainRight}
    | _::xs => {c with gate := {c.gate with u := {c.gate.u with copyA := xs}}}
  | .drainRight =>
    match c.gate.v.copyA with
    | [] => {c with phase := .advance}
    | _::xs => {c with gate := {c.gate with v := {c.gate.v with copyA := xs}}}
  | .advance =>
    { c with
      phase := .next
      index := {c.index with pc := .scan, source := ()::c.index.source}
      gate := restart c.gate }
  | .emit => {c with phase := .done, out := c.acc::c.out}
  | .done | .mismatch => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (w u v : List K) : Config :=
  ⟨.init,StackFanoutMachine.start false [],[],[],ProductGateMachine.start w u v [],true,[]⟩

def ready (w u v : List K) (i left : ℕ) (acc : Bool) : Config :=
  ⟨.next,StackFanoutMachine.start false (List.replicate i ()),List.replicate left (),[],
    ProductGateMachine.start w u v [],acc,[]⟩

end Patience.Orders.FieldSearch.ProductScanMachine
