module
public import Patience.OrdersTernarySameMachine
public import Patience.OrdersCountedModulusCorrect
public import Patience.OrdersSquareOuterCorrect

/-! # Physical fullField Boolean from canonical trit operands
The modulus selector runs first, even when an operand option is absent.
For two present operands, the exact rail equality scan precedes the
existing source difference. Only unequal operands reach the square
decision. The square stage uses the proved Boolean-equivalent existing
short-circuit squareBit; no gate subtotal is computed. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldMachine

inductive Phase where
  | modulus | same | difference | square | emit (b : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 7 × Bool
  | .modulus => (0,false)
  | .same => (1,false)
  | .difference => (2,false)
  | .square => (3,false)
  | .emit b => (4,b)
  | .done => (5,false)
  | .invalid => (6,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  presentLeft : Bool
  presentRight : Bool
  mdl : CountedModulusMachine.Config
  eq : TernarySameMachine.Config
  dif : TernaryDifferenceMachine.Config
  sq : SquareOuterMachine.Config
  out : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × Bool × Bool × CountedModulusMachine.Control × TernarySameMachine.Control ×
  TernaryDifferenceMachine.Control × SquareOuterMachine.Control

def control (c : Config) : Control :=
  ⟨c.phase,c.presentLeft,c.presentRight,CountedModulusMachine.control c.mdl,
    c.eq.pc,c.dif.pc,SquareOuterMachine.control c.sq⟩

/-- Equality uses the actual operand banks, not a copied list. -/
def sameView (c : Config) : TernarySameMachine.Config :=
  {c.eq with left := c.dif.left, right := c.dif.right}

def sameWrite (c : Config) (q : TernarySameMachine.Config) : Config :=
  { c with
    dif := {c.dif with left := q.left, right := q.right}
    eq := {q with left := [], right := []} }

theorem same_alias (c : Config) (q : TernarySameMachine.Config) :
    sameView (sameWrite c q)=q := by cases q; rfl

def squareX (s : SquareOuterMachine.Config) : List K := s.inner.scan.gate.lookup.word

def setSquareX (s : SquareOuterMachine.Config) (xs : List K) : SquareOuterMachine.Config :=
  {s with inner := {s.inner with scan := {s.inner.scan with gate := {s.inner.scan.gate with
    lookup := {s.inner.scan.gate.lookup with word := xs}}}}}

/-- The square stage's m and x banks are the selected modulus and
difference-output stacks already present on the physical machine. -/
def squareView (c : Config) : SquareOuterMachine.Config :=
  setSquareX (SquareOuterMachine.setModulus c.sq (CountedModulusMachine.candidate c.mdl)) c.dif.output

def squareWrite (c : Config) (q : SquareOuterMachine.Config) : Config :=
  { c with
    mdl := CountedModulusMachine.setCandidate c.mdl (SquareOuterMachine.modulus q)
    dif := {c.dif with output := squareX q}
    sq := setSquareX (SquareOuterMachine.setModulus q []) [] }

theorem square_alias (c : Config) (q : SquareOuterMachine.Config) :
    squareView (squareWrite c q)=q := by
  cases q with
  | mk p i it w out =>
    cases i with
    | mk ip s ii iw io =>
      cases s with
      | mk sp ix r q g sa so =>
        cases g with
        | mk gp y gi gs gm l go =>
          cases l
          cases gm with | mk mp u v mi cv ml mo => cases u; rfl

def step (c : Config) : Config :=
  match c.phase with
  | .modulus =>
    if c.mdl.phase=.done then
      match c.mdl.out with
      | true::_ =>
        {c with phase := if c.presentLeft && c.presentRight then .same else .emit true}
      | _ => {c with phase := .emit true}
    else {c with mdl := CountedModulusMachine.step c.mdl}
  | .same =>
    if c.eq.pc=.done then
      match c.eq.out with
      | true::_ => {c with phase := .emit false}
      | false::_ => {c with phase := .difference}
      | [] => {c with phase := .invalid}
    else sameWrite c (TernarySameMachine.step (sameView c))
  | .difference =>
    if c.dif.pc=.done then {c with phase := .square}
    else {c with dif := TernaryDifferenceMachine.step c.dif}
  | .square =>
    if c.sq.phase=.done then
      match c.sq.out with
      | b::_ => {c with phase := .emit b}
      | [] => {c with phase := .invalid}
    else squareWrite c (SquareOuterMachine.step (squareView c))
  | .emit b => {c with phase := .done, out := b::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (degree : List Unit) (x y : Option (List K)) : Config :=
  ⟨.modulus,x.isSome,y.isSome,CountedModulusMachine.start degree,
    TernarySameMachine.start [] [],TernaryDifferenceMachine.start (x.getD []) (y.getD []),
    SquareOuterMachine.start [] [],[]⟩

end Patience.Orders.FieldSearch.FullFieldMachine
