module
public import Patience.OrdersFactorDispatchMachine

/-! # One physical mixed-radix tensor head
The two raw words are fixed-width little-endian, and the operand
suffix width is supplied on one shared (w+1)-bit divisor stack. The
same checked divider runs twice and restores the divisor on both calls.
Both local quotients are physically routed to the factor dispatcher.
The two exact tail remainders stay in their bit-stack banks. -/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadMachine

open Patience.Orders.Binary

inductive Phase where
  | reverseRaw (left : Bool) | putRaw (left bit : Bool)
  | divide (left : Bool)
  | reverseQ (left : Bool) | putQ (left bit : Bool)
  | restoreQ (left : Bool) | putFactor (left bit : Bool)
  | dispatch | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 9 × Bool × Bool
  | .reverseRaw l => (0,l,false)
  | .putRaw l b => (1,l,b)
  | .divide l => (2,l,false)
  | .reverseQ l => (3,l,false)
  | .putQ l b => (4,l,b)
  | .restoreQ l => (5,l,false)
  | .putFactor l b => (6,l,b)
  | .dispatch => (7,false,false)
  | .done => (8,false,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  rawL : List Bool
  rawR : List Bool
  divisor : List Bool
  divL : DivisionMachine.Config
  divR : DivisionMachine.Config
  work : List Bool
  factor : FactorDispatchMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × DivisionMachine.Phase × ConditionalMachine.Control ×
  DivisionMachine.Phase × ConditionalMachine.Control × FactorDispatchMachine.Control

def control (c : Config) : Control :=
  ⟨c.phase,c.divL.pc,c.divL.sub.pc,c.divR.pc,c.divR.sub.pc,FactorDispatchMachine.control c.factor⟩

def raw (l : Bool) (c : Config) : List Bool := if l then c.rawL else c.rawR
def setRaw (l : Bool) (c : Config) (xs : List Bool) : Config :=
  if l then {c with rawL := xs} else {c with rawR := xs}

def divBank (l : Bool) (c : Config) : DivisionMachine.Config := if l then c.divL else c.divR
def setDivBank (l : Bool) (c : Config) (q : DivisionMachine.Config) : Config :=
  if l then {c with divL := q} else {c with divR := q}

/-- The two uses of the divisor name the same actual restored stack. -/
def divView (l : Bool) (c : Config) : DivisionMachine.Config :=
  {divBank l c with divisor := c.divisor}

def divWrite (l : Bool) (c : Config) (q : DivisionMachine.Config) : Config :=
  {setDivBank l c {q with divisor := []} with divisor := q.divisor}

theorem div_alias (l : Bool) (c : Config) (q : DivisionMachine.Config) :
    divView l (divWrite l c q)=q := by cases l <;> cases q <;> rfl

def setDividend (l : Bool) (c : Config) (xs : List Bool) : Config :=
  setDivBank l c {divBank l c with dividend := xs}
def setQuotient (l : Bool) (c : Config) (xs : List Bool) : Config :=
  setDivBank l c {divBank l c with quotient := xs}

def putLocal (l b : Bool) (f : FactorDispatchMachine.Config) : FactorDispatchMachine.Config :=
  match f with
  | .pending t deg xs ys => if l then .pending t deg (b::xs) ys else .pending t deg xs (b::ys)
  | _ => f

def step (c : Config) : Config :=
  match c.phase with
  | .reverseRaw l =>
    match raw l c with
    | [] => {c with phase := .divide l}
    | x::xs => {setRaw l c xs with phase := .putRaw l x}
  | .putRaw l x =>
    {setDividend l c (x::(divBank l c).dividend) with phase := .reverseRaw l}
  | .divide l =>
    if (divBank l c).pc=.done then {c with phase := .reverseQ l}
    else divWrite l c (DivisionMachine.step (divView l c))
  | .reverseQ l =>
    match (divBank l c).quotient with
    | [] => {c with phase := .restoreQ l}
    | x::xs => {setQuotient l c xs with phase := .putQ l x}
  | .putQ l x => {c with phase := .reverseQ l, work := x::c.work}
  | .restoreQ l =>
    match c.work with
    | [] => {c with phase := if l then .reverseRaw false else .dispatch}
    | x::xs => {c with phase := .putFactor l x, work := xs}
  | .putFactor l x => {c with phase := .restoreQ l, factor := putLocal l x c.factor}
  | .dispatch =>
    if FactorDispatchMachine.done c.factor then {c with phase := .done}
    else {c with factor := FactorDispatchMachine.step c.factor}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (f : Factor) (xs ys divisor : List Bool) : Config :=
  ⟨.reverseRaw true,xs,ys,divisor,DivisionMachine.start [] [],
    DivisionMachine.start [] [],[],FactorDispatchMachine.start f [] []⟩

end Patience.Orders.Query.RadixFactorHeadMachine
