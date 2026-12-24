module
public import Patience.OrdersConditionalMachine
public import Patience.OrdersBinaryDivide

/-! # Bit-stack control for existing binary long division
The driver moves one bit per stack transition. Its inner phase calls the
actual finite-state conditional machine, not an atomic arithmetic operation.
The high-to-low dividend and low-to-high divisor are separate input stacks. -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionMachine

abbrev Inner := ConditionalMachine.Config

inductive Phase where
  | initRead
  | initSave (b : Bool)
  | initZero
  | initRestoreRead
  | initRestoreWrite (b : Bool)
  | digit
  | shift (b : Bool)
  | packDiv
  | packRem (d : Bool)
  | saveDiv (x d : Bool)
  | putX (x d : Bool)
  | putD (d : Bool)
  | discardTop
  | packetRead
  | packetWrite (b : Bool)
  | divisorRead
  | divisorWrite (b : Bool)
  | launch
  | inner
  | readFlag
  | writeQuotient (b : Bool)
  | payloadRead
  | payloadWrite (b : Bool)
  | remainderRead
  | remainderWrite (b : Bool)
  | done
  | malformed
deriving DecidableEq, Repr

def phaseCode : Phase → Fin 27 × Bool × Bool
  | .digit => (0,false,false)
  | .shift b => (1,b,false)
  | .packDiv => (2,false,false)
  | .packRem d => (3,d,false)
  | .saveDiv x d => (4,x,d)
  | .putX x d => (5,x,d)
  | .putD d => (6,d,false)
  | .discardTop => (7,false,false)
  | .packetRead => (8,false,false)
  | .packetWrite b => (9,b,false)
  | .divisorRead => (10,false,false)
  | .divisorWrite b => (11,b,false)
  | .launch => (12,false,false)
  | .inner => (13,false,false)
  | .readFlag => (14,false,false)
  | .writeQuotient b => (15,b,false)
  | .payloadRead => (16,false,false)
  | .payloadWrite b => (17,b,false)
  | .remainderRead => (18,false,false)
  | .remainderWrite b => (19,b,false)
  | .done => (20,false,false)
  | .malformed => (21,false,false)
  | .initRead => (22,false,false)
  | .initSave b => (23,b,false)
  | .initZero => (24,false,false)
  | .initRestoreRead => (25,false,false)
  | .initRestoreWrite b => (26,b,false)

theorem phaseCode_injective : Function.Injective phaseCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff]

instance : Finite Phase := Finite.of_injective phaseCode phaseCode_injective

structure Config where
  pc : Phase
  dividend : List Bool
  divisor : List Bool
  quotient : List Bool
  remainder : List Bool
  saved : List Bool
  packet : List Bool
  sub : Inner
deriving DecidableEq, Repr

def cleanInner : Inner := ⟨.done,[],[],[],[]⟩

def step (c : Config) : Config :=
  match c.pc with
  | .initRead =>
    match c.divisor with
    | [] => {c with pc := .initRestoreRead}
    | b::bs => {c with pc := .initSave b, divisor := bs}
  | .initSave b => {c with pc := .initZero, saved := b::c.saved}
  | .initZero => {c with pc := .initRead, remainder := false::c.remainder}
  | .initRestoreRead =>
    match c.saved with
    | [] => {c with pc := .digit}
    | b::bs => {c with pc := .initRestoreWrite b, saved := bs}
  | .initRestoreWrite b => {c with pc := .initRestoreRead, divisor := b::c.divisor}
  | .digit =>
    match c.dividend with
    | [] => {c with pc := .done}
    | b::bs => {c with pc := .shift b, dividend := bs}
  | .shift b => {c with pc := .packDiv, remainder := b::c.remainder}
  | .packDiv =>
    match c.divisor with
    | [] => {c with pc := .discardTop}
    | d::ds => {c with pc := .packRem d, divisor := ds}
  | .packRem d =>
    match c.remainder with
    | [] => {c with pc := .malformed}
    | x::xs => {c with pc := .saveDiv x d, remainder := xs}
  | .saveDiv x d => {c with pc := .putX x d, saved := d::c.saved}
  | .putX x d => {c with pc := .putD d, packet := x::c.packet}
  | .putD d => {c with pc := .packDiv, packet := d::c.packet}
  | .discardTop =>
    match c.remainder with
    | [] => {c with pc := .malformed}
    | _::xs => {c with pc := .packetRead, remainder := xs}
  | .packetRead =>
    match c.packet with
    | [] => {c with pc := .divisorRead}
    | b::bs => {c with pc := .packetWrite b, packet := bs}
  | .packetWrite b =>
    {c with pc := .packetRead, sub := {c.sub with input := b::c.sub.input}}
  | .divisorRead =>
    match c.saved with
    | [] => {c with pc := .launch}
    | b::bs => {c with pc := .divisorWrite b, saved := bs}
  | .divisorWrite b => {c with pc := .divisorRead, divisor := b::c.divisor}
  | .launch => {c with pc := .inner, sub := {c.sub with pc := .left false}}
  | .inner =>
    if c.sub.pc = .done then {c with pc := .readFlag}
    else {c with sub := ConditionalMachine.step c.sub}
  | .readFlag =>
    match c.sub.output with
    | [] => {c with pc := .malformed}
    | b::bs => {c with pc := .writeQuotient b, sub := {c.sub with output := bs}}
  | .writeQuotient b => {c with pc := .payloadRead, quotient := b::c.quotient}
  | .payloadRead =>
    match c.sub.output with
    | [] => {c with pc := .remainderRead}
    | b::bs => {c with pc := .payloadWrite b, sub := {c.sub with output := bs}}
  | .payloadWrite b => {c with pc := .payloadRead, packet := b::c.packet}
  | .remainderRead =>
    match c.packet with
    | [] => {c with pc := .digit}
    | b::bs => {c with pc := .remainderWrite b, packet := bs}
  | .remainderWrite b => {c with pc := .remainderRead, remainder := b::c.remainder}
  | .done | .malformed => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def digitState (dividend divisor quotient remainder : List Bool) : Config :=
  ⟨.digit,dividend,divisor,quotient,remainder,[],[],cleanInner⟩

/-- Start with only the two input stacks populated. The zero remainder is
initialized by scanning and then restoring the divisor. -/
def start (dividend divisor : List Bool) : Config :=
  ⟨.initRead,dividend,divisor,[],[],[],[],cleanInner⟩

end Patience.Orders.Binary.DivisionMachine
