module
public import Patience.OrdersSplitDegreeCorrect

/-! # Physical exhaustive degree driver for Gates.testRun

One remaining-site token is made per target coefficient, so the actual
indices are exactly 0 through a-1, even after false. Each split consumes a
physical unary copy of the persistent degree. The original target stays
in the same bank; the positive split's wrapped u is erased explicitly. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ModulusDegreeMachine

open Patience.Orders

inductive Phase where
  | seed | save (x : K) | mark | restore | replace (x : K)
  | next | copyDegree | test | clear | advance | emit | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 13 × K
  | .seed => (0,0)
  | .save x => (1,x)
  | .mark => (2,0)
  | .restore => (3,0)
  | .replace x => (4,x)
  | .next => (5,0)
  | .copyDegree => (6,0)
  | .test => (7,0)
  | .clear => (8,0)
  | .advance => (9,0)
  | .emit => (10,0)
  | .done => (11,0)
  | .invalid => (12,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  split : SplitDegreeMachine.Config
  index : StackFanoutMachine.Config Unit
  remaining : List Unit
  scratch : List K
  acc : Bool
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × SplitDegreeMachine.Control × StackFanoutMachine.PC Unit × Bool × Bool

def control (c : Config) : Control :=
  ⟨c.phase,SplitDegreeMachine.control c.split,c.index.pc,c.index.twice,c.acc⟩

def word (c : Config) : List K := SplitFactorRowMachine.wordW c.split.row

def setWord (c : Config) (ws : List K) : Config :=
  {c with split := {c.split with row := SplitFactorRowMachine.setW c.split.row ws}}

def residual (c : Config) : List K := SplitDegreeMachine.candidate c.split

def setResidual (c : Config) (xs : List K) : Config :=
  {c with split := SplitDegreeMachine.setCandidate c.split xs}

def splitView (c : Config) : SplitDegreeMachine.Config :=
  {c.split with degree := c.index.copyA}

def splitWrite (c : Config) (s : SplitDegreeMachine.Config) : Config :=
  {c with index := {c.index with copyA := s.degree}, split := {s with degree := []}}

theorem split_alias (c : Config) (s : SplitDegreeMachine.Config) :
    splitView (splitWrite c s)=s := by cases s; rfl

/-- Restart changes only finite state. The previously live u stack is
erased by `clear`; neither the original w nor any other bank is moved. -/
def restart (s : SplitDegreeMachine.Config) : SplitDegreeMachine.Config :=
  {s with phase := .seedFirst, row := SplitDegreeMachine.restart s.row, iter := .read true, acc := true}

def step (c : Config) : Config :=
  match c.phase with
  | .seed =>
    match word c with
    | [] => {c with phase := .restore}
    | x::xs => {setWord c xs with phase := .save x}
  | .save x => {c with phase := .mark, scratch := x::c.scratch}
  | .mark => {c with phase := .seed, remaining := ()::c.remaining}
  | .restore =>
    match c.scratch with
    | [] => {c with phase := .next}
    | x::xs => {c with phase := .replace x, scratch := xs}
  | .replace x => {setWord c (x::word c) with phase := .restore}
  | .next =>
    match c.remaining with
    | [] => {c with phase := .emit}
    | _::xs => {c with phase := .copyDegree, remaining := xs}
  | .copyDegree =>
    if c.index.pc=.done then {c with phase := .test}
    else {c with index := StackFanoutMachine.step c.index}
  | .test =>
    if c.split.phase=.done then
      match c.split.out with
      | [] => {c with phase := .invalid}
      | b::bs =>
        { c with
          phase := .clear
          split := {c.split with out := bs}
          acc := c.acc && b }
    else splitWrite c (SplitDegreeMachine.step (splitView c))
  | .clear =>
    match residual c with
    | [] => {c with phase := .advance}
    | _::xs => setResidual c xs
  | .advance =>
    { c with
      phase := .next
      index := {c.index with pc := .scan, source := ()::c.index.source}
      split := restart c.split }
  | .emit => {c with phase := .done, out := c.acc::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (w : List K) : Config :=
  ⟨.seed,SplitDegreeMachine.start w [],StackFanoutMachine.start false [],[],[],true,[]⟩

def ready (w : List K) (i left : ℕ) (b : Bool) : Config :=
  ⟨.next,SplitDegreeMachine.start w [],StackFanoutMachine.start false (List.replicate i ()),
    List.replicate left (),[],b,[]⟩

end Patience.Orders.FieldSearch.ModulusDegreeMachine
