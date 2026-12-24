module
public import Patience.OrdersProductScanCorrect
public import Patience.OrdersSquareWitnessSelectorSite
public import Patience.OrdersFieldSelectionCost

/-! # Physical exhaustive v row of the modulus factor test

With w and u fixed, this is the counted splitRun's inner AND of
negated productRun results. It visits all v, even after finding a
factor. The two original word stacks physically determine the degree
difference used to initialize the v bank. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitFactorRowMachine

inductive Phase where
  | seedSkip | saveU (u : K) | skipW | saveW (w : K)
  | seedRest | saveTail (w : K) | pushZero
  | restoreW | putW (w : K) | restoreU | putU (u : K)
  | test | clear | advance | emit | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 17 × K
  | .seedSkip => (0,0)
  | .saveU u => (1,u)
  | .skipW => (2,0)
  | .saveW w => (3,w)
  | .seedRest => (4,0)
  | .saveTail w => (5,w)
  | .pushZero => (6,0)
  | .restoreW => (7,0)
  | .putW w => (8,w)
  | .restoreU => (9,0)
  | .putU u => (10,u)
  | .test => (11,0)
  | .clear => (12,0)
  | .advance => (13,0)
  | .emit => (14,0)
  | .done => (15,0)
  | .invalid => (16,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  scan : ProductScanMachine.Config
  iter : TernaryIterator.Control
  workW : List K
  workU : List K
  iterWork : List K
  acc : Bool
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × ProductScanMachine.Control × TernaryIterator.Control × Bool

def control (c : Config) : Control := ⟨c.phase,ProductScanMachine.control c.scan,c.iter,c.acc⟩

def wordW (c : Config) : List K := c.scan.gate.lookup.word
def wordU (c : Config) : List K := c.scan.gate.u.source
def wordV (c : Config) : List K := c.scan.gate.v.source

def setWords (c : Config) (ws us vs : List K) : Config :=
  {c with scan := {c.scan with gate := {c.scan.gate with
    lookup := {c.scan.gate.lookup with word := ws}
    u := {c.scan.gate.u with source := us}
    v := {c.scan.gate.v with source := vs}}}}

def setW (c : Config) (xs : List K) : Config := setWords c xs (wordU c) (wordV c)
def setU (c : Config) (xs : List K) : Config := setWords c (wordW c) xs (wordV c)
def setV (c : Config) (xs : List K) : Config := setWords c (wordW c) (wordU c) xs

def iterView (c : Config) : TernaryIterator.Config := ⟨c.iter,wordV c,c.iterWork⟩

def iterWrite (c : Config) (t : TernaryIterator.Config) : Config :=
  {setV c t.word with iter := t.pc, iterWork := t.work}

theorem iter_alias (c : Config) (t : TernaryIterator.Config) :
    iterView (iterWrite c t)=t := by cases t; rfl

def restart (s : ProductScanMachine.Config) : ProductScanMachine.Config :=
  {s with phase := .init, index := {s.index with pc := .scan}, acc := true}

def step (c : Config) : Config :=
  match c.phase with
  | .seedSkip =>
    match wordU c with
    | [] => {c with phase := .seedRest}
    | u::us => {setU c us with phase := .saveU u}
  | .saveU u => {c with phase := .skipW, workU := u::c.workU}
  | .skipW =>
    match wordW c with
    | [] => {c with phase := .invalid}
    | w::ws => {setW c ws with phase := .saveW w}
  | .saveW w => {c with phase := .seedSkip, workW := w::c.workW}
  | .seedRest =>
    match wordW c with
    | [] => {c with phase := .restoreW}
    | w::ws => {setW c ws with phase := .saveTail w}
  | .saveTail w => {c with phase := .pushZero, workW := w::c.workW}
  | .pushZero => {setV c (0::wordV c) with phase := .seedRest}
  | .restoreW =>
    match c.workW with
    | [] => {c with phase := .restoreU}
    | w::ws => {c with phase := .putW w, workW := ws}
  | .putW w => {setW c (w::wordW c) with phase := .restoreW}
  | .restoreU =>
    match c.workU with
    | [] => {c with phase := .test}
    | u::us => {c with phase := .putU u, workU := us}
  | .putU u => {setU c (u::wordU c) with phase := .restoreU}
  | .test =>
    if c.scan.phase=.done then
      match c.scan.out with
      | [] => {c with phase := .invalid}
      | b::bs =>
        { c with
          phase := .clear
          scan := {c.scan with out := bs}
          acc := c.acc && !b }
    else {c with scan := ProductScanMachine.step c.scan}
  | .clear =>
    match c.scan.index.source with
    | [] => {c with phase := .advance}
    | _::xs => {c with scan := {c.scan with index := {c.scan.index with source := xs}}}
  | .advance =>
    match c.iter with
    | .ready true => {c with phase := .emit}
    | .ready false => {c with phase := .test, scan := restart c.scan, iter := .read true}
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

def start (w u : List K) : Config := ⟨.seedSkip,ProductScanMachine.start w u [],.read true,[],[],[],true,[]⟩

def testReady (w u v : List K) (b : Bool) : Config :=
  ⟨.test,ProductScanMachine.start w u v,.read true,[],[],[],b,[]⟩

end Patience.Orders.FieldSearch.SplitFactorRowMachine
