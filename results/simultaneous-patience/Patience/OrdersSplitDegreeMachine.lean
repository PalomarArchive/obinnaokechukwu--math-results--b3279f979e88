module
public import Patience.OrdersSplitFactorRowCorrect

/-! # Physical degree-fixed exhaustive splitRun
The input includes w's canonical trit stack and unary degree d. Zero
matches the source split's immediate true branch. Positive d physically
constructs u's initial zero word, then the outer loop calls the verified
v row for every source u, clearing each row's residual v bank before
advancing u. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitDegreeMachine

inductive Phase where
  | seedFirst | seedMore | pushZero | test | clear | advance | emit | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 9
  | .seedFirst => 0 | .seedMore => 1 | .pushZero => 2 | .test => 3
  | .clear => 4 | .advance => 5 | .emit => 6 | .done => 7 | .invalid => 8

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  row : SplitFactorRowMachine.Config
  degree : List Unit
  iter : TernaryIterator.Control
  work : List K
  acc : Bool
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × SplitFactorRowMachine.Control × TernaryIterator.Control × Bool

def control (c : Config) : Control := ⟨c.phase,SplitFactorRowMachine.control c.row,c.iter,c.acc⟩

def candidate (c : Config) : List K := SplitFactorRowMachine.wordU c.row
def residual (c : Config) : List K := SplitFactorRowMachine.wordV c.row

def setCandidate (c : Config) (xs : List K) : Config :=
  {c with row := SplitFactorRowMachine.setU c.row xs}

def setResidual (c : Config) (xs : List K) : Config :=
  {c with row := SplitFactorRowMachine.setV c.row xs}

def iterView (c : Config) : TernaryIterator.Config := ⟨c.iter,candidate c,c.work⟩

def iterWrite (c : Config) (z : TernaryIterator.Config) : Config :=
  {setCandidate c z.word with iter := z.pc, work := z.work}

theorem iterator_alias (c : Config) (z : TernaryIterator.Config) :
    iterView (iterWrite c z)=z := by cases z; rfl

/-- Only metadata changes; `clear` physically erased the wrapped v
bank, and the row endpoint verifies all other temporary banks empty. -/
def restart (r : SplitFactorRowMachine.Config) : SplitFactorRowMachine.Config :=
  {r with phase := .seedSkip, iter := .read true, acc := true, scan := SplitFactorRowMachine.restart r.scan}

def step (c : Config) : Config :=
  match c.phase with
  | .seedFirst =>
    match c.degree with
    | [] => {c with phase := .emit}
    | _::xs => {c with phase := .pushZero, degree := xs}
  | .seedMore =>
    match c.degree with
    | [] => {c with phase := .test}
    | _::xs => {c with phase := .pushZero, degree := xs}
  | .pushZero => {setCandidate c (0::candidate c) with phase := .seedMore}
  | .test =>
    if c.row.phase=.done then
      match c.row.out with
      | [] => {c with phase := .invalid}
      | b::bs =>
        { c with
          phase := .clear
          row := {c.row with out := bs}
          acc := c.acc && b }
    else {c with row := SplitFactorRowMachine.step c.row}
  | .clear =>
    match residual c with
    | [] => {c with phase := .advance}
    | _::xs => setResidual c xs
  | .advance =>
    match c.iter with
    | .ready true => {c with phase := .emit}
    | .ready false => {c with phase := .test, row := restart c.row, iter := .read true}
    | _ => iterWrite c (TernaryIterator.step (iterView c))
  | .emit => {c with phase := .done, out := c.acc::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (w : List K) (degree : List Unit) : Config :=
  ⟨.seedFirst,SplitFactorRowMachine.start w [],degree,.read true,[],true,[]⟩

def testReady (w u : List K) (acc : Bool) : Config :=
  ⟨.test,SplitFactorRowMachine.start w u,[],.read true,[],acc,[]⟩

end Patience.Orders.FieldSearch.SplitDegreeMachine
