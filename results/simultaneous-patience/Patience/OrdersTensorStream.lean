module
public import Patience.OrdersRadixFactorHeadCorrect

/-! # Physical transfer of one prepared mixed-radix record
A sequential input stack uses a finite alphabet. Each record supplies
the factor tag, unary degree symbols, and a high-to-low divisor word;
one pop and one push per payload symbol transfers the input to the
actual degree and little-endian divisor stacks respectively.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorStreamMachine

open Patience.Orders.Binary

inductive Symbol where
  | tag (t : FactorDispatchMachine.Tag)
  | tick | degreeEnd | digit (b : Bool) | wordEnd
deriving DecidableEq, Repr

private def symbolCode : Symbol → Option FactorDispatchMachine.Tag × Fin 5 × Bool
  | .tag t => (some t,0,false)
  | .tick => (none,0,false)
  | .degreeEnd => (none,1,false)
  | .digit b => (none,2,b)
  | .wordEnd => (none,3,false)

instance : Finite Symbol := Finite.of_injective symbolCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [symbolCode,Prod.ext_iff])

inductive Phase where
  | readTag
  | readDegree (t : FactorDispatchMachine.Tag) | putDegree (t : FactorDispatchMachine.Tag)
  | readWord (t : FactorDispatchMachine.Tag) | putWord (t : FactorDispatchMachine.Tag) (b : Bool)
  | ready (t : FactorDispatchMachine.Tag) | exhausted | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Option FactorDispatchMachine.Tag × Fin 8 × Bool
  | .readTag => (none,0,false)
  | .readDegree t => (some t,1,false)
  | .putDegree t => (some t,2,false)
  | .readWord t => (some t,3,false)
  | .putWord t b => (some t,4,b)
  | .ready t => (some t,5,false)
  | .exhausted => (none,6,false)
  | .invalid => (none,7,false)

instance : Finite Phase := Finite.of_injective phaseCode (by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  source : List Symbol
  degree : List Unit
  divisor : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.phase,c.source with
  | .readTag,[] => {c with phase := .exhausted}
  | .readTag,.tag t::xs => {c with phase := .readDegree t, source := xs}
  | .readDegree t,.tick::xs => {c with phase := .putDegree t, source := xs}
  | .putDegree t,_ => {c with phase := .readDegree t, degree := ()::c.degree}
  | .readDegree t,.degreeEnd::xs => {c with phase := .readWord t, source := xs}
  | .readWord t,.digit b::xs => {c with phase := .putWord t b, source := xs}
  | .putWord t b,_ => {c with phase := .readWord t, divisor := b::c.divisor}
  | .readWord t,.wordEnd::xs => {c with phase := .ready t, source := xs}
  | .ready _,_ | .exhausted,_ | .invalid,_ => c
  | _,_ => {c with phase := .invalid}

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def record (f : Factor) (d : List Bool) : List Symbol :=
  .tag (FactorDispatchMachine.tag f) :: (FactorDispatchMachine.degree f).map (fun _ => .tick) ++
    .degreeEnd :: d.reverse.map .digit ++ [.wordEnd]

/-- This is a relation/encoding of the initial physical stream, not
a procedure that creates the stream from an unprepared Lean list. -/
def prepared (w : ℕ) : List Factor → List Symbol
  | [] => []
  | f::fs => record f (bits (w+1) (width fs)) ++ prepared w fs

def start (xs : List Symbol) : Config := ⟨.readTag,xs,[],[]⟩

def transferPrice (w : ℕ) (f : Factor) : ℕ := 2*(FactorDispatchMachine.degree f).length+2*(w+1)+3

end Patience.Orders.Query.TensorStreamMachine
