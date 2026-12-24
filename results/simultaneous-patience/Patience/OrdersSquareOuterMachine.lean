module
public import Patience.OrdersSquareWitnessSelectorFrame

/-! # Physical outer short-circuit squareBit loop

On each physically enumerated y, run the verified inner selector. Stop
on its first success, retaining both y and v as actual stored words.
On failure explicitly discard the wrapped zero v stack, advance y using
the exact ternary iterator, and restart only the control state. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareOuterMachine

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
  inner : SquareWitnessSelector.Config
  iter : TernaryIterator.Control
  scratch : List K
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × SquareWitnessSelector.Control × TernaryIterator.Control

def control (c : Config) : Control := ⟨c.phase,SquareWitnessSelector.control c.inner,c.iter⟩

def candidate (c : Config) : List K := c.inner.scan.gate.y.source

def witness (c : Config) : List K := SquareWitnessSelector.candidate c.inner

def modulus (c : Config) : List K := c.inner.scan.gate.multiple.u.source

def setCandidate (c : Config) (xs : List K) : Config :=
  {c with inner := SquareWitnessSelector.setY c.inner xs}

def setModulus (c : Config) (xs : List K) : Config :=
  {c with inner := {c.inner with scan := {c.inner.scan with gate := {c.inner.scan.gate with
    multiple := {c.inner.scan.gate.multiple with
      u := {c.inner.scan.gate.multiple.u with source := xs}}}}}}

def setWitness (c : Config) (xs : List K) : Config :=
  {c with inner := SquareWitnessSelector.setCandidate c.inner xs}

def iterView (c : Config) : TernaryIterator.Config := ⟨c.iter,candidate c,c.scratch⟩

def iterWrite (c : Config) (t : TernaryIterator.Config) : Config :=
  {setCandidate c t.word with iter := t.pc, scratch := t.work}

theorem iter_alias (c : Config) (t : TernaryIterator.Config) :
    iterView (iterWrite c t)=t := by cases t; rfl

def restart (s : SquareWitnessSelector.Config) : SquareWitnessSelector.Config :=
  {s with phase := .seed, scan := SquareWitnessSelector.restart s.scan, iter := .read true}

def step (c : Config) : Config :=
  match c.phase with
  | .seed =>
    match modulus c with
    | [] => {c with phase := .restore}
    | x::xs => {setModulus c xs with phase := .save x}
  | .save x => {c with phase := .zero, scratch := x::c.scratch}
  | .zero => {setCandidate c (0::candidate c) with phase := .seed}
  | .restore =>
    match c.scratch with
    | [] => {c with phase := .test}
    | x::xs => {c with phase := .replace x, scratch := xs}
  | .replace x => {setModulus c (x::modulus c) with phase := .restore}
  | .test =>
    if c.inner.phase=.done then
      match c.inner.out with
      | [] => {c with phase := .invalid}
      | b::bs =>
        { c with
          phase := if b then .emit true else .clear
          inner := {c.inner with out := bs} }
    else {c with inner := SquareWitnessSelector.step c.inner}
  | .clear =>
    match witness c with
    | [] => {c with phase := .advance}
    | _::xs => setWitness c xs
  | .advance =>
    match c.iter with
    | .ready true => {c with phase := .emit false}
    | .ready false => {c with phase := .test, inner := restart c.inner, iter := .read true}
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

def start (m x : List K) : Config := ⟨.seed,SquareWitnessSelector.start m x [],.read true,[],[]⟩

def testReady (m x y : List K) : Config :=
  ⟨.test,SquareWitnessSelector.start m x y,.read true,[],[]⟩

end Patience.Orders.FieldSearch.SquareOuterMachine
