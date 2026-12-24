module
public import Patience.OrdersTensorStreamGenerator

/-! # Physically prepend the actual TensorStreamGenerator input record
Use the stored little-endian factor size and actual unary degree tape.
Each tag/marker/size/degree symbol is written by a single push to the
existing right-to-left record stream, with all consumed symbols paid. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeFactorRecordWriter

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Payload := List TensorStreamGenerator.Symbol

inductive Phase
  | tag (t : FactorDispatchMachine.Tag) | degree | putTick | sizeEnd | size
  | putSize (b : Bool) | beginFactor | done
deriving DecidableEq, Repr

private def code : Phase → Fin 8 × Bool × Option FactorDispatchMachine.Tag
  | .tag t => (0,false,some t)
  | .degree => (1,false,none)
  | .putTick => (2,false,none)
  | .sizeEnd => (3,false,none)
  | .size => (4,false,none)
  | .putSize b => (5,b,none)
  | .beginFactor => (6,false,none)
  | .done => (7,false,none)

instance : Finite Phase := Finite.of_injective code (by
  intro a b h
  cases a <;> cases b <;> simp_all [code,Prod.ext_iff])

structure Config where
  pc : Phase
  size : Word
  degree : Tape
  out : Payload
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .tag t => {c with pc := .degree,out := .tag t::c.out}
  | .degree =>
    match c.degree with
    | [] => {c with pc := .sizeEnd}
    | ()::u => {c with pc := .putTick,degree := u}
  | .putTick => {c with pc := .degree,out := .tick::c.out}
  | .sizeEnd => {c with pc := .size,out := .sizeEnd::c.out}
  | .size =>
    match c.size with
    | [] => {c with pc := .beginFactor}
    | b::bs => {c with pc := .putSize b,size := bs}
  | .putSize b => {c with pc := .size,out := .sizeBit b::c.out}
  | .beginFactor => {c with pc := .done,out := .beginFactor::c.out}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (x : Word) (j : Tape) (tag : FactorDispatchMachine.Tag) (tail : Payload) : Config :=
  ⟨.tag tag,x,j,tail⟩

def price (w d : ℕ) := 2*(w+d)+5

theorem physical_degree (x : Word) (u : Tape) (tail : Payload) :
    run (2*u.length+1) ⟨.degree,x,u,tail⟩=
      ⟨.sizeEnd,x,[],List.replicate u.length .tick++tail⟩ := by
  induction u generalizing tail with
  | nil => rfl
  | cons a u ih =>
    cases a
    rw [List.length_cons,show 2*(u.length+1)+1=2+(2*u.length+1) by omega,run_add]
    change run (2*u.length+1) ⟨.degree,x,u,.tick::tail⟩=_
    rw [ih,List.replicate_succ',List.append_assoc,List.singleton_append]

theorem physical_size (x : Word) (tail : Payload) :
    run (2*x.length+1) ⟨.size,x,[],tail⟩=
      ⟨.beginFactor,[],[],x.reverse.map .sizeBit++tail⟩ := by
  induction x generalizing tail with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1=2+(2*x.length+1) by omega,run_add]
    change run (2*x.length+1) ⟨.size,x,[],.sizeBit b::tail⟩=_
    rw [ih,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]

theorem physical_record (x : Word) (u : Tape) (tag : FactorDispatchMachine.Tag) (tail : Payload) :
    run (price x.length u.length) (start x u tag tail)=
      ⟨.done,[],[],.beginFactor::x.reverse.map .sizeBit++
        .sizeEnd::List.replicate u.length .tick++ .tag tag::tail⟩ := by
  have h0 : run 1 (start x u tag tail)=⟨.degree,x,u,.tag tag::tail⟩ := rfl
  have h1 := physical_degree x u (.tag tag::tail)
  have h2 : run 1 ⟨.sizeEnd,x,[],List.replicate u.length .tick++ .tag tag::tail⟩=
      ⟨.size,x,[],.sizeEnd::List.replicate u.length .tick++ .tag tag::tail⟩ := rfl
  have h3 := physical_size x (.sizeEnd::List.replicate u.length .tick++ .tag tag::tail)
  rw [show price x.length u.length=1+(2*u.length+1)+1+(2*x.length+1)+1 by unfold price; omega,
    run_add (1+(2*u.length+1)+1+(2*x.length+1)) 1,
    run_add (1+(2*u.length+1)+1) (2*x.length+1),
    run_add (1+(2*u.length+1)) 1,run_add 1 (2*u.length+1),h0,h1,h2,h3]
  simp only [run,step,List.append_assoc,List.cons_append]

theorem physical_inputRecord (w : ℕ) (f : Factor) (tail : Payload) :
    run (price (w+1) (FactorDispatchMachine.degree f).length)
      (start (bits (w+1) (size f)) (FactorDispatchMachine.degree f) (FactorDispatchMachine.tag f) tail)=
        ⟨.done,[],[],TensorStreamGenerator.inputRecord w f++tail⟩ := by
  have h := physical_record (bits (w+1) (size f)) (FactorDispatchMachine.degree f)
    (FactorDispatchMachine.tag f) tail
  simpa only [bits_length,TensorStreamGenerator.inputRecord,TensorStreamGenerator.metadata,
    List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using h

end Patience.Orders.Query.RecipeFactorRecordWriter
