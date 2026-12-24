module
public import Patience.OrdersRootScanCorrect
public import Patience.OrdersTernaryIteratorWords

/-! # Physical short-circuit selector for the inner squareBit loop

With m,x,y fixed, test the actual rootRun predicate for each source
candidate v in canonical order. On failure increment v with the existing
ternary iterator; on success the actual stored v is returned unchanged.
The initial zero candidate is physically constructed by scanning and
restoring y, without requiring an encoded count. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareWitnessSelector

inductive Phase where
  | seed | save (x : K) | zero | restore | replace (x : K)
  | test | clear | advance | emit (b : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 11 × K × Bool
  | .seed => (0,0,false)
  | .save x => (1,x,false)
  | .zero => (2,0,false)
  | .restore => (3,0,false)
  | .replace x => (4,x,false)
  | .test => (5,0,false)
  | .clear => (6,0,false)
  | .advance => (7,0,false)
  | .emit b => (8,0,b)
  | .done => (9,0,false)
  | .invalid => (10,0,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  scan : RootScanMachine.Config
  iter : TernaryIterator.Control
  scratch : List K
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × RootScanMachine.Control × TernaryIterator.Control

def control (c : Config) : Control := ⟨c.phase,RootScanMachine.control c.scan,c.iter⟩

def candidate (c : Config) : List K := c.scan.gate.multiple.v.source

def setCandidate (c : Config) (xs : List K) : Config :=
  {c with scan := {c.scan with gate := {c.scan.gate with
    multiple := {c.scan.gate.multiple with v := {c.scan.gate.multiple.v with source := xs}}}}}

def setY (c : Config) (xs : List K) : Config :=
  {c with scan := {c.scan with gate := {c.scan.gate with y := {c.scan.gate.y with source := xs}}}}

def iterView (c : Config) : TernaryIterator.Config := ⟨c.iter,candidate c,c.scratch⟩

def iterWrite (c : Config) (t : TernaryIterator.Config) : Config :=
  {setCandidate c t.word with iter := t.pc, scratch := t.work}

theorem iter_alias (c : Config) (t : TernaryIterator.Config) :
    iterView (iterWrite c t)=t := by cases t; rfl

/-- Restart touches only phase/finite controls. `clear` has popped all the
previous site's remaining persistent index symbols. -/
def restart (s : RootScanMachine.Config) : RootScanMachine.Config :=
  {s with phase := .init, index := {s.index with pc := .scan}, acc := true}

def step (c : Config) : Config :=
  match c.phase with
  | .seed =>
    match c.scan.gate.y.source with
    | [] => {c with phase := .restore}
    | x::xs => {setY c xs with phase := .save x}
  | .save x => {c with phase := .zero, scratch := x::c.scratch}
  | .zero => {setCandidate c (0::candidate c) with phase := .seed}
  | .restore =>
    match c.scratch with
    | [] => {c with phase := .test}
    | x::xs => {c with phase := .replace x, scratch := xs}
  | .replace x => {setY c (x::c.scan.gate.y.source) with phase := .restore}
  | .test =>
    if c.scan.phase=.done then
      match c.scan.out with
      | [] => {c with phase := .invalid}
      | b::bs =>
        { c with
          phase := if b then .emit true else .clear
          scan := {c.scan with out := bs} }
    else {c with scan := RootScanMachine.step c.scan}
  | .clear =>
    match c.scan.index.source with
    | [] => {c with phase := .advance}
    | _::xs => {c with scan := {c.scan with index := {c.scan.index with source := xs}}}
  | .advance =>
    match c.iter with
    | .ready true => {c with phase := .emit false}
    | .ready false => {c with phase := .test, scan := restart c.scan, iter := .read true}
    | _ => iterWrite c (TernaryIterator.step (iterView c))
  | .emit b => {c with phase := .done, out := b::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (m x y : List K) : Config := ⟨.seed,RootScanMachine.start m x y [],.read true,[],[]⟩

def testReady (m x y v : List K) : Config :=
  ⟨.test,RootScanMachine.start m x y v,.read true,[],[]⟩

end Patience.Orders.FieldSearch.SquareWitnessSelector
