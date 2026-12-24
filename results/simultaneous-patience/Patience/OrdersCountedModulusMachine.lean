module
public import Patience.OrdersModulusDegreeCorrect

/-! # Physical first successful candidate of Gates.countedModulus
A unary degree input builds one all-zero word. The checked exhaustive
testRun scans its degrees. The controller stops immediately on the first
accepted candidate; on failure it physically clears the degree counter
and advances the canonical trit word. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.CountedModulusMachine

inductive Phase where
  | seed | pushZero | test | clear | advance | emit (b : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 8 × Bool
  | .seed => (0,false)
  | .pushZero => (1,false)
  | .test => (2,false)
  | .clear => (3,false)
  | .advance => (4,false)
  | .emit b => (5,b)
  | .done => (6,false)
  | .invalid => (7,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  scan : ModulusDegreeMachine.Config
  degree : List Unit
  iter : TernaryIterator.Control
  work : List K
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × ModulusDegreeMachine.Control × TernaryIterator.Control

def control (c : Config) : Control := ⟨c.phase,ModulusDegreeMachine.control c.scan,c.iter⟩

def candidate (c : Config) : List K := ModulusDegreeMachine.word c.scan
def setCandidate (c : Config) (xs : List K) : Config := {c with scan := ModulusDegreeMachine.setWord c.scan xs}

def iterView (c : Config) : TernaryIterator.Config := ⟨c.iter,candidate c,c.work⟩

def iterWrite (c : Config) (t : TernaryIterator.Config) : Config :=
  {setCandidate c t.word with iter := t.pc, work := t.work}

theorem iter_alias (c : Config) (t : TernaryIterator.Config) :
    iterView (iterWrite c t)=t := by cases t; rfl

/-- Only finite metadata is restarted. The old persistent degree stack
was explicitly cleared; the next trit word is already in the same bank. -/
def restart (s : ModulusDegreeMachine.Config) : ModulusDegreeMachine.Config :=
  {s with phase := .seed, index := {s.index with pc := .scan}, acc := true}

def step (c : Config) : Config :=
  match c.phase with
  | .seed =>
    match c.degree with
    | [] => {c with phase := .test}
    | _::ds => {c with phase := .pushZero, degree := ds}
  | .pushZero => {setCandidate c (0::candidate c) with phase := .seed}
  | .test =>
    if c.scan.phase=.done then
      match c.scan.out with
      | [] => {c with phase := .invalid}
      | b::bs =>
        { c with
          phase := if b then .emit true else .clear
          scan := {c.scan with out := bs} }
    else {c with scan := ModulusDegreeMachine.step c.scan}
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

def start (degree : List Unit) : Config := ⟨.seed,ModulusDegreeMachine.start [],degree,.read true,[],[]⟩

def testReady (w : List K) : Config := ⟨.test,ModulusDegreeMachine.start w,[],.read true,[],[]⟩

end Patience.Orders.FieldSearch.CountedModulusMachine
