module
public import Patience.OrdersAdditionMachine

/-! # Bit-stack control for original schoolbook multiplication
Each multiplier bit drives a shift, factor mask, and the actual finite-state
addition machine. The two operands are on separate high-to-low and
low-to-high stacks. The machine preserves its factor input. -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationMachine

abbrev Inner := AdditionMachine.Config

inductive Phase where
  | initRead
  | initSave (b : Bool)
  | initZero
  | initRestoreRead
  | initRestoreWrite (b : Bool)
  | digit
  | shift (b : Bool)
  | packFactor (b : Bool)
  | packAcc (b y : Bool)
  | saveFactor (b x y : Bool)
  | putX (b x y : Bool)
  | putMasked (b y : Bool)
  | discardTop
  | packetRead
  | packetWrite (b : Bool)
  | factorRead
  | factorWrite (b : Bool)
  | launch
  | inner
  | payloadRead
  | payloadWrite (b : Bool)
  | accumulatorRead
  | accumulatorWrite (b : Bool)
  | done
  | malformed
deriving DecidableEq, Repr

def phaseCode : Phase → Fin 25 × Bool × Bool × Bool
  | .digit => (0,false,false,false)
  | .shift b => (1,b,false,false)
  | .packFactor b => (2,b,false,false)
  | .packAcc b y => (3,b,y,false)
  | .saveFactor b x y => (4,b,x,y)
  | .putX b x y => (5,b,x,y)
  | .putMasked b y => (6,b,y,false)
  | .discardTop => (7,false,false,false)
  | .packetRead => (8,false,false,false)
  | .packetWrite b => (9,b,false,false)
  | .factorRead => (10,false,false,false)
  | .factorWrite b => (11,b,false,false)
  | .launch => (12,false,false,false)
  | .inner => (13,false,false,false)
  | .payloadRead => (14,false,false,false)
  | .payloadWrite b => (15,b,false,false)
  | .accumulatorRead => (16,false,false,false)
  | .accumulatorWrite b => (17,b,false,false)
  | .done => (18,false,false,false)
  | .malformed => (19,false,false,false)
  | .initRead => (20,false,false,false)
  | .initSave b => (21,b,false,false)
  | .initZero => (22,false,false,false)
  | .initRestoreRead => (23,false,false,false)
  | .initRestoreWrite b => (24,b,false,false)

theorem phaseCode_injective : Function.Injective phaseCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff]

instance : Finite Phase := Finite.of_injective phaseCode phaseCode_injective

structure Config where
  pc : Phase
  multiplier : List Bool
  factor : List Bool
  accumulator : List Bool
  saved : List Bool
  packet : List Bool
  sub : Inner
deriving DecidableEq, Repr

def cleanInner : Inner := ⟨.done,[],[],[]⟩

def step (c : Config) : Config :=
  match c.pc with
  | .initRead =>
    match c.factor with
    | [] => {c with pc := .initRestoreRead}
    | b::bs => {c with pc := .initSave b, factor := bs}
  | .initSave b => {c with pc := .initZero, saved := b::c.saved}
  | .initZero => {c with pc := .initRead, accumulator := false::c.accumulator}
  | .initRestoreRead =>
    match c.saved with
    | [] => {c with pc := .digit}
    | b::bs => {c with pc := .initRestoreWrite b, saved := bs}
  | .initRestoreWrite b => {c with pc := .initRestoreRead, factor := b::c.factor}
  | .digit =>
    match c.multiplier with
    | [] => {c with pc := .done}
    | b::bs => {c with pc := .shift b, multiplier := bs}
  | .shift b => {c with pc := .packFactor b, accumulator := false::c.accumulator}
  | .packFactor b =>
    match c.factor with
    | [] => {c with pc := .discardTop}
    | y::ys => {c with pc := .packAcc b y, factor := ys}
  | .packAcc b y =>
    match c.accumulator with
    | [] => {c with pc := .malformed}
    | x::xs => {c with pc := .saveFactor b x y, accumulator := xs}
  | .saveFactor b x y => {c with pc := .putX b x y, saved := y::c.saved}
  | .putX b x y => {c with pc := .putMasked b y, packet := x::c.packet}
  | .putMasked b y => {c with pc := .packFactor b, packet := (b && y)::c.packet}
  | .discardTop =>
    match c.accumulator with
    | [] => {c with pc := .malformed}
    | _::xs => {c with pc := .packetRead, accumulator := xs}
  | .packetRead =>
    match c.packet with
    | [] => {c with pc := .factorRead}
    | b::bs => {c with pc := .packetWrite b, packet := bs}
  | .packetWrite b =>
    {c with pc := .packetRead, sub := {c.sub with input := b::c.sub.input}}
  | .factorRead =>
    match c.saved with
    | [] => {c with pc := .launch}
    | b::bs => {c with pc := .factorWrite b, saved := bs}
  | .factorWrite b => {c with pc := .factorRead, factor := b::c.factor}
  | .launch => {c with pc := .inner, sub := {c.sub with pc := .read true}}
  | .inner =>
    if c.sub.pc = .done then {c with pc := .payloadRead}
    else {c with sub := AdditionMachine.step c.sub}
  | .payloadRead =>
    match c.sub.output with
    | [] => {c with pc := .accumulatorRead}
    | b::bs => {c with pc := .payloadWrite b, sub := {c.sub with output := bs}}
  | .payloadWrite b => {c with pc := .payloadRead, packet := b::c.packet}
  | .accumulatorRead =>
    match c.packet with
    | [] => {c with pc := .digit}
    | b::bs => {c with pc := .accumulatorWrite b, packet := bs}
  | .accumulatorWrite b => {c with pc := .accumulatorRead, accumulator := b::c.accumulator}
  | .done | .malformed => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def digitState (multiplier factor accumulator : List Bool) : Config :=
  ⟨.digit,multiplier,factor,accumulator,[],[],cleanInner⟩

/-- Start with only the two input stacks populated. The zero accumulator is
initialized by scanning and then restoring the factor. -/
def start (multiplier factor : List Bool) : Config :=
  ⟨.initRead,multiplier,factor,[],[],[],cleanInner⟩

end Patience.Orders.Binary.MultiplicationMachine
