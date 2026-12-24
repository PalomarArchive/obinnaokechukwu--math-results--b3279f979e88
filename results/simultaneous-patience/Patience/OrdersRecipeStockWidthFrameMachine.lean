module
public import Patience.OrdersRecipeStockWidthPaddingMachine
public import Patience.OrdersSpanPacketMachine

/-! # Actual W-wide cap and template assembly
Consume the old cap word and unary padding count. Real pushes create
the wider cap and a distinct width template, and physical reversal
restores little-endian order. No preexisting W-word or W-token tape. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockWidthFrameMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool

inductive Phase
  | read | writeBit (b : Bool) | writeZero | pad | writePadBit | writePadZero
  | restore | output (b : Bool) | done
deriving DecidableEq, Repr

private def code : Phase → Fin 9 × Bool
  | .read => (0,false)
  | .writeBit b => (1,b)
  | .writeZero => (2,false)
  | .pad => (3,false)
  | .writePadBit => (4,false)
  | .writePadZero => (5,false)
  | .restore => (6,false)
  | .output b => (7,b)
  | .done => (8,false)

instance : Finite Phase := Finite.of_injective code (by
  intro a b h
  cases a <;> cases b <;> simp_all [code,Prod.ext_iff])

structure Config where
  pc : Phase
  src : Word
  pad : Tape
  rev : Word
  template : Word
  out : Word
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.src with
    | [] => {c with pc := .pad}
    | b::bs => {c with pc := .writeBit b,src := bs}
  | .writeBit b => {c with pc := .writeZero,rev := b::c.rev}
  | .writeZero => {c with pc := .read,template := false::c.template}
  | .pad =>
    match c.pad with
    | [] => {c with pc := .restore}
    | ()::us => {c with pc := .writePadBit,pad := us}
  | .writePadBit => {c with pc := .writePadZero,rev := false::c.rev}
  | .writePadZero => {c with pc := .pad,template := false::c.template}
  | .restore =>
    match c.rev with
    | [] => {c with pc := .done}
    | b::bs => {c with pc := .output b,rev := bs}
  | .output b => {c with pc := .restore,out := b::c.out}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (x : Word) (p : Tape) : Config := ⟨.read,x,p,[],[],[]⟩

def result (c : Config) : Option (Word × Word) :=
  match c.pc with
  | .done => some (c.out,c.template)
  | _ => none

def price (ell p : ℕ) := 5*(ell+p)+3

theorem physical_read (x : Word) (p : Tape) (rev : Word) (a : ℕ) :
    run (3*x.length+1) ⟨.read,x,p,rev,List.replicate a false,[]⟩=
      ⟨.pad,[],p,x.reverse++rev,List.replicate (x.length+a) false,[]⟩ := by
  induction x generalizing a rev with
  | nil => simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.reverse_nil,List.nil_append]; rfl
  | cons b bs ih =>
    rw [List.length_cons,show 3*(bs.length+1)+1=3+(3*bs.length+1) by omega,run_add]
    change run (3*bs.length+1) ⟨.read,bs,p,b::rev,List.replicate (a+1) false,[]⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show bs.length+(a+1)=bs.length+1+a by omega]

theorem physical_pad (n a : ℕ) (rev : Word) :
    run (3*n+1) ⟨.pad,[],List.replicate n (),rev,List.replicate a false,[]⟩=
      ⟨.restore,[],[],List.replicate n false++rev,List.replicate (n+a) false,[]⟩ := by
  induction n generalizing a rev with
  | zero => simp only [Nat.zero_add,List.replicate_zero,List.nil_append]; rfl
  | succ n ih =>
    rw [show 3*(n+1)+1=3+(3*n+1) by omega,run_add]
    change run (3*n+1) ⟨.pad,[],List.replicate n (),false::rev,List.replicate (a+1) false,[]⟩=_
    rw [ih,List.replicate_succ']
    rw [List.append_assoc,List.singleton_append,show n+(a+1)=n+1+a by omega]

theorem physical_restore (rev t out : Word) :
    run (2*rev.length+1) ⟨.restore,[],[],rev,t,out⟩=
      ⟨.done,[],[],[],t,rev.reverse++out⟩ := by
  induction rev generalizing out with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.restore,[],[],bs,t,b::out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem physical_frame (x : Word) (n : ℕ) :
    run (price x.length n) (start x (List.replicate n ()))=
      ⟨.done,[],[],[],List.replicate (x.length+n) false,x++List.replicate n false⟩ := by
  have h0 := physical_read x (List.replicate n ()) [] 0
  have h1 := physical_pad n x.length x.reverse
  have h2 := physical_restore (List.replicate n false++x.reverse) (List.replicate (n+x.length) false) []
  simp only [List.append_nil,Nat.add_zero] at h0
  simp only [List.length_append,List.length_replicate,List.length_reverse,List.reverse_append,
    List.reverse_reverse,List.reverse_replicate,List.append_nil,Nat.add_comm n x.length] at h2 ⊢
  rw [show price x.length n=(3*x.length+1)+(3*n+1)+(2*(x.length+n)+1) by unfold price; omega]
  rw [run_add ((3*x.length+1)+(3*n+1)) (2*(x.length+n)+1),
    run_add (3*x.length+1) (3*n+1)]
  change run _ (run _ (run _ ⟨.read,x,List.replicate n (),[],List.replicate 0 false,[]⟩))=_
  rw [h0,h1]
  rw [Nat.add_comm n x.length]
  exact h2

theorem physical_source_W (L R : ℕ) :
    let ell := inputLength R
    let pad := 96*L^2+13
    run (price ell pad) (start (bits ell R) (List.replicate pad ()))=
      ⟨.done,[],[],[],List.replicate (W L R) false,bits (W L R) R⟩ := by
  have h : R<2^(inputLength R) := Nat.lt_pow_succ_log_self (by decide) R
  have ht := physical_frame (bits (inputLength R) R) (96*L^2+13)
  rw [bits_length,SpanPacketMachine.high_zeros h] at ht
  have hw : inputLength R+(96*L^2+13)=W L R := by unfold W; omega
  simpa only [hw] using ht

end Patience.Orders.Query.RecipeStockWidthFrameMachine
