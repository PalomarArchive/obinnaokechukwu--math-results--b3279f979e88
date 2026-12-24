module
public import Patience.OrdersRootGateCorrect
public import Patience.OrdersProductScanMachine

/-! # Exhaustive physical quotient witness scan
Both coefficient convolutions are the source rootGate calls. The target
physically generates two tokens per coefficient and its single leading
token; an independent unary index is copied for each site. All five
temporary trit banks are drained before reusing the same site storage. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootScanMachine

open Patience.Orders

inductive Residual where
  | y | yyLeft | yyRight | mvLeft | mvRight
deriving DecidableEq, Repr

private def residualCode : Residual → Fin 5
  | .y => 0 | .yyLeft => 1 | .yyRight => 2 | .mvLeft => 3 | .mvRight => 4

instance : Finite Residual := Finite.of_injective residualCode
  (by intro a b e; cases a <;> cases b <;> simp_all [residualCode])

inductive Phase where
  | init | initSave (x : K) | initMark | initMarkAgain | initLeading | restore | replace (x : K)
  | next | copyIndex | gate | drain (r : Residual) | advance | emit | done | mismatch
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 15 × K × Residual
  | .init => (0,0,.y)
  | .initSave x => (1,x,.y)
  | .initMark => (2,0,.y)
  | .initMarkAgain => (3,0,.y)
  | .initLeading => (4,0,.y)
  | .restore => (5,0,.y)
  | .replace x => (6,x,.y)
  | .next => (7,0,.y)
  | .copyIndex => (8,0,.y)
  | .gate => (9,0,.y)
  | .drain r => (10,0,r)
  | .advance => (11,0,.y)
  | .emit => (12,0,.y)
  | .done => (13,0,.y)
  | .mismatch => (14,0,.y)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  index : StackFanoutMachine.Config Unit
  remaining : List Unit
  scratch : List K
  gate : RootGateMachine.Config
  acc : Bool
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × StackFanoutMachine.PC Unit × Bool × RootGateMachine.Control × Bool

def control (c : Config) : Control :=
  ⟨c.phase,c.index.pc,c.index.twice,RootGateMachine.control c.gate,c.acc⟩

def gateView (c : Config) : RootGateMachine.Config := {c.gate with index := c.index.copyA}

def gateWrite (c : Config) (g : RootGateMachine.Config) : Config :=
  { c with
    index := {c.index with copyA := g.index}
    gate := {g with index := []} }

theorem gate_alias (c : Config) (g : RootGateMachine.Config) :
    gateView (gateWrite c g)=g := by cases g; rfl

def restart (g : RootGateMachine.Config) : RootGateMachine.Config :=
  let sq := ProductScanMachine.restart g.square
  let mv := ProductScanMachine.restart g.multiple
  { g with
    phase := .copyY
    y := {g.y with pc := .scan}
    square := {sq with
      conv := {sq.conv with
        left := {sq.conv.left with pc := .seek false true}
        right := {sq.conv.right with pc := .seek false false}}}
    multiple := {mv with conv := {mv.conv with right := {mv.conv.right with pc := .seek false false}}}
    lookup := {g.lookup with pc := .seek false} }

def residual (r : Residual) (g : RootGateMachine.Config) : List K :=
  match r with
  | .y => g.y.copyA
  | .yyLeft => g.square.u.copyA
  | .yyRight => g.square.v.copyA
  | .mvLeft => g.multiple.u.copyA
  | .mvRight => g.multiple.v.copyA

def setResidual (r : Residual) (g : RootGateMachine.Config) (xs : List K) : RootGateMachine.Config :=
  match r with
  | .y => {g with y := {g.y with copyA := xs}}
  | .yyLeft => {g with square := {g.square with u := {g.square.u with copyA := xs}}}
  | .yyRight => {g with square := {g.square with v := {g.square.v with copyA := xs}}}
  | .mvLeft => {g with multiple := {g.multiple with u := {g.multiple.u with copyA := xs}}}
  | .mvRight => {g with multiple := {g.multiple with v := {g.multiple.v with copyA := xs}}}

def afterDrain : Residual → Phase
  | .y => .drain .yyLeft
  | .yyLeft => .drain .yyRight
  | .yyRight => .drain .mvLeft
  | .mvLeft => .drain .mvRight
  | .mvRight => .advance

theorem residual_set (r : Residual) (g : RootGateMachine.Config) (xs : List K) :
    residual r (setResidual r g xs)=xs := by cases r <;> rfl

theorem residual_set_set (r : Residual) (g : RootGateMachine.Config) (xs ys : List K) :
    setResidual r (setResidual r g xs) ys=setResidual r g ys := by cases r <;> rfl

def step (c : Config) : Config :=
  match c.phase with
  | .init =>
    match c.gate.lookup.word with
    | x::xs => {c with phase := .initSave x, gate := {c.gate with lookup := {c.gate.lookup with word := xs}}}
    | [] => {c with phase := .initLeading}
  | .initSave x => {c with phase := .initMark, scratch := x::c.scratch}
  | .initMark => {c with phase := .initMarkAgain, remaining := ()::c.remaining}
  | .initMarkAgain => {c with phase := .init, remaining := ()::c.remaining}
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
      | b::bs => {c with phase := .drain .y, acc := c.acc && b, gate := {c.gate with out := bs}}
    else gateWrite c (RootGateMachine.step (gateView c))
  | .drain r =>
    match residual r c.gate with
    | [] => {c with phase := afterDrain r}
    | _::xs => {c with gate := setResidual r c.gate xs}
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

def start (m x y v : List K) : Config :=
  ⟨.init,StackFanoutMachine.start false [],[],[],RootGateMachine.start m x y v [],true,[]⟩

def ready (m x y v : List K) (i left : ℕ) (acc : Bool) : Config :=
  ⟨.next,StackFanoutMachine.start false (List.replicate i ()),List.replicate left (),[],
    RootGateMachine.start m x y v [],acc,[]⟩

end Patience.Orders.FieldSearch.RootScanMachine
