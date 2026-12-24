module
public import Patience.OrdersRectangleFrontMachine

/-! # Exact interleaved input, preserving both operands and adding five high zeros
Every scan transition pops or pushes one bit or changes only finite
control. Widening writes ten physical high zero rails; the original
input owners are restored and no bit-list concat is done by the machine.
-/
@[expose] public section
namespace Patience.Orders.Query.SpanPacketMachine

open Patience.Orders.Binary
open ConditionalMachine (interleave)

inductive Phase
  | left | right (x : Bool) | saveL (x y : Bool) | saveR (x y : Bool)
  | pushL (x y : Bool) | pushR (y : Bool) | pad (n : Fin 11)
  | restoreL | putL (x : Bool) | restoreR | putR (y : Bool)
  | reverse | putPacket (x : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 15 × Bool × Bool × Fin 11
  | .left => (0,false,false,0)
  | .right x => (1,x,false,0)
  | .saveL x y => (2,x,y,0)
  | .saveR x y => (3,x,y,0)
  | .pushL x y => (4,x,y,0)
  | .pushR y => (5,y,false,0)
  | .pad n => (6,false,false,n)
  | .restoreL => (7,false,false,0)
  | .putL x => (8,x,false,0)
  | .restoreR => (9,false,false,0)
  | .putR y => (10,y,false,0)
  | .reverse => (11,false,false,0)
  | .putPacket x => (12,x,false,0)
  | .done => (13,false,false,0)
  | .invalid => (14,false,false,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  widen : Bool
  left : List Bool
  right : List Bool
  saveL : List Bool
  saveR : List Bool
  reversed : List Bool
  packet : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × Bool
def control (c : Config) : Control := ⟨c.pc,c.widen⟩

def step (c : Config) : Config :=
  match c.pc with
  | .left =>
    match c.left with
    | [] => {c with pc := .pad (if c.widen then 10 else 0)}
    | x::xs => {c with pc := .right x, left := xs}
  | .right x =>
    match c.right with
    | [] => {c with pc := .invalid}
    | y::ys => {c with pc := .saveL x y, right := ys}
  | .saveL x y => {c with pc := .saveR x y, saveL := x::c.saveL}
  | .saveR x y => {c with pc := .pushL x y, saveR := y::c.saveR}
  | .pushL x y => {c with pc := .pushR y, reversed := x::c.reversed}
  | .pushR y => {c with pc := .left, reversed := y::c.reversed}
  | .pad n =>
    if n.val=0 then {c with pc := .restoreL}
    else {c with pc := .pad ⟨n.val-1,by omega⟩, reversed := false::c.reversed}
  | .restoreL =>
    match c.saveL with
    | [] => {c with pc := .restoreR}
    | x::xs => {c with pc := .putL x, saveL := xs}
  | .putL x => {c with pc := .restoreL, left := x::c.left}
  | .restoreR =>
    match c.saveR with
    | [] => {c with pc := .reverse}
    | y::ys => {c with pc := .putR y, saveR := ys}
  | .putR y => {c with pc := .restoreR, right := y::c.right}
  | .reverse =>
    match c.reversed with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .putPacket x,reversed := xs}
  | .putPacket x => {c with pc := .reverse,packet := x::c.packet}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem join {n k : ℕ} {c d e : Config} (h : run n c=d) (g : run k d=e) :
    run (n+k) c=e := by rw [run_add,h,g]

def start (widen : Bool) (xs ys : List Bool) : Config := ⟨.left,widen,xs,ys,[],[],[],[]⟩

theorem scan (xs ys ls rs z out : List Bool) (widen : Bool) (h : xs.length=ys.length) :
    run (6*xs.length+1) ⟨.left,widen,xs,ys,ls,rs,z,out⟩=
      ⟨.pad (if widen then 10 else 0),widen,[],[],xs.reverse++ls,ys.reverse++rs,
        (interleave xs ys).reverse++z,out⟩ := by
  induction xs generalizing ys ls rs z with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 6*(xs.length+1)+1=6+(6*xs.length+1) by omega,run_add]
      change run (6*xs.length+1) ⟨.left,widen,xs,ys,x::ls,y::rs,y::x::z,out⟩=_
      rw [ih _ _ _ _ h]
      simp only [interleave,List.reverse_cons,List.append_assoc,List.singleton_append]

      rfl
theorem fixed_pad (widen : Bool) (ls rs z out : List Bool) :
    run (if widen then 11 else 1)
      ⟨.pad (if widen then 10 else 0),widen,[],[],ls,rs,z,out⟩=
      ⟨.restoreL,widen,[],[],ls,rs,List.replicate (if widen then 10 else 0) false++z,out⟩ := by
  cases widen <;> rfl

theorem restore_left (c : Config) (xs : List Bool) :
    run (2*xs.length+1) {c with pc := .restoreL,saveL := xs}=
      {c with pc := .restoreR, left := xs.reverse++c.left,saveL := []} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with left := x::c.left} with pc := .restoreL,saveL := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_right (c : Config) (ys : List Bool) :
    run (2*ys.length+1) {c with pc := .restoreR,saveR := ys}=
      {c with pc := .reverse, right := ys.reverse++c.right,saveR := []} := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons,show 2*(ys.length+1)+1=2+(2*ys.length+1) by omega,run_add]
    change run (2*ys.length+1) {{c with right := y::c.right} with pc := .restoreR,saveR := ys}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem reverse_packet (c : Config) (xs : List Bool) :
    run (2*xs.length+1) {c with pc := .reverse,reversed := xs}=
      {c with pc := .done, packet := xs.reverse++c.packet,reversed := []} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with packet := x::c.packet} with pc := .reverse,reversed := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem interleave_append (xs ys zs ts : List Bool) (h : xs.length=ys.length) :
    interleave (xs++zs) (ys++ts)=interleave xs ys++interleave zs ts := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,interleave,ih _ h]

def price (widen : Bool) (w : ℕ) := 14*w+(if widen then 35 else 5)

theorem packet_input (widen : Bool) (xs ys : List Bool) (h : xs.length=ys.length) :
    run (price widen xs.length) (start widen xs ys)=
      let p := List.replicate (if widen then 5 else 0) false
      ⟨.done,widen,xs,ys,[],[],[],interleave (xs++p) (ys++p)⟩ := by
  let z := List.replicate (if widen then 10 else 0) false++(interleave xs ys).reverse
  have e0 := scan xs ys [] [] [] [] widen h
  simp only [List.append_nil] at e0
  have e1 := fixed_pad widen xs.reverse ys.reverse (interleave xs ys).reverse []
  have e2 := restore_left ⟨.restoreL,widen,[],[],xs.reverse,ys.reverse,z,[]⟩ xs.reverse
  have e3 := restore_right ⟨.restoreR,widen,xs,[],[],ys.reverse,z,[]⟩ ys.reverse
  have e4 := reverse_packet ⟨.reverse,widen,xs,ys,[],[],z,[]⟩ z
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at e2 e3 e4
  rw [←h] at e3
  have ht : z.length=2*xs.length+(if widen then 10 else 0) := by
    simp only [z,List.length_append,List.length_replicate,List.length_reverse,
      ConditionalMachine.interleave_length xs ys h]
    omega
  have hf : price widen xs.length =
      6*xs.length+1+(if widen then 11 else 1)+(2*xs.length+1)+(2*xs.length+1)+(2*z.length+1) := by
    rw [ht]
    cases widen <;> simp [price] <;> omega
  have hp : z.reverse=interleave (xs++List.replicate (if widen then 5 else 0) false)
      (ys++List.replicate (if widen then 5 else 0) false) := by
    rw [interleave_append _ _ _ _ h]
    simp only [z,List.reverse_append,List.reverse_reverse,List.reverse_replicate]
    cases widen <;> rfl
  rw [hf]
  simpa only [start,hp] using join (join (join (join e0 e1) e2) e3) e4

theorem high_zeros {w n : ℕ} (h : n<2^w) (k : ℕ) :
    bits w n++List.replicate k false=bits (w+k) n := by
  induction w generalizing n with
  | zero =>
    have hn : n=0 := by simpa using h
    subst n
    induction k with
    | zero => rfl
    | succ k ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih
  | succ w ih =>
    have hh : n/2<2^w := by rw [pow_succ] at h; omega
    rw [show w+1+k=w+k+1 by omega]
    simp only [bits,List.cons_append,ih hh]

theorem widened_operand_input {w m n : ℕ} (hm : m<2^w) (hn : n<2^w) :
    run (price true w) (start true (bits w m) (bits w n))=
      ⟨.done,true,bits w m,bits w n,[],[],[],interleave (bits (w+5) m) (bits (w+5) n)⟩ := by
  have h := packet_input true (bits w m) (bits w n) (by simp [bits_length])
  simpa only [bits_length,ite_true,high_zeros hm,high_zeros hn] using h

end Patience.Orders.Query.SpanPacketMachine
