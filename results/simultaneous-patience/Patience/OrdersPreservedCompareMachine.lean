module
public import Patience.OrdersConditionalMachine
public import Patience.OrdersCostRectangle

/-! # Two-bank preserving projection of the source conditional
The rectangle front end only uses the unsigned comparison rail.
This machine executes the original subtract cell and keeps both input
words by reversing them onto physical scratch and then restoring them.
-/
@[expose] public section
namespace Patience.Orders.Query.PreservedCompareMachine

open Patience.Orders.Binary

inductive Phase
  | left (borrow : Bool) | right (borrow x : Bool) | saveL (borrow x y : Bool)
  | saveR (borrow y : Bool) | restoreL (ge : Bool) | putL (ge bit : Bool)
  | restoreR (ge : Bool) | putR (ge bit : Bool) | done (ge : Bool) | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 10 × Bool × Bool × Bool
  | .left b => (0,b,false,false)
  | .right b x => (1,b,x,false)
  | .saveL b x y => (2,b,x,y)
  | .saveR b y => (3,b,y,false)
  | .restoreL b => (4,b,false,false)
  | .putL b x => (5,b,x,false)
  | .restoreR b => (6,b,false,false)
  | .putR b x => (7,b,x,false)
  | .done b => (8,b,false,false)
  | .invalid => (9,false,false,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  left : List Bool
  right : List Bool
  saveL : List Bool
  saveR : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .left b =>
    match c.left with
    | [] => {c with pc := .restoreL (!b)}
    | x::xs => {c with pc := .right b x, left := xs}
  | .right b x =>
    match c.right with
    | [] => {c with pc := .invalid}
    | y::ys => {c with pc := .saveL b x y, right := ys}
  | .saveL b x y => {c with pc := .saveR (cell x y b).2 y, saveL := x::c.saveL}
  | .saveR b y => {c with pc := .left b, saveR := y::c.saveR}
  | .restoreL b =>
    match c.saveL with
    | [] => {c with pc := .restoreR b}
    | x::xs => {c with pc := .putL b x, saveL := xs}
  | .putL b x => {c with pc := .restoreL b, left := x::c.left}
  | .restoreR b =>
    match c.saveR with
    | [] => {c with pc := .done b}
    | y::ys => {c with pc := .putR b y, saveR := ys}
  | .putR b y => {c with pc := .restoreR b, right := y::c.right}
  | .done _ | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (xs ys : List Bool) : Config := ⟨.left false,xs,ys,[],[]⟩

theorem scan (xs ys ls rs : List Bool) (b : Bool) (h : xs.length=ys.length) :
    run (4*xs.length+1) ⟨.left b,xs,ys,ls,rs⟩ =
      ⟨.restoreL (!(subtract xs ys b).2),[],[],xs.reverse++ls,ys.reverse++rs⟩ := by
  induction xs generalizing ys ls rs b with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 4*(xs.length+1)+1=4+(4*xs.length+1) by omega,run_add]
      change run (4*xs.length+1) ⟨.left (cell x y b).2,xs,ys,x::ls,y::rs⟩=_
      rw [ih _ _ _ _ h]
      simp only [subtract,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_left (xs ys ls rs : List Bool) (b : Bool) :
    run (2*ls.length+1) ⟨.restoreL b,xs,ys,ls,rs⟩ =
      ⟨.restoreR b,ls.reverse++xs,ys,[],rs⟩ := by
  induction ls generalizing xs with
  | nil => rfl
  | cons l ls ih =>
    rw [List.length_cons,show 2*(ls.length+1)+1=2+(2*ls.length+1) by omega,run_add]
    change run (2*ls.length+1) ⟨.restoreL b,l::xs,ys,ls,rs⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_right (xs ys ls rs : List Bool) (b : Bool) :
    run (2*rs.length+1) ⟨.restoreR b,xs,ys,ls,rs⟩ =
      ⟨.done b,xs,rs.reverse++ys,ls,[]⟩ := by
  induction rs generalizing ys with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,show 2*(rs.length+1)+1=2+(2*rs.length+1) by omega,run_add]
    change run (2*rs.length+1) ⟨.restoreR b,xs,r::ys,ls,rs⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def price (w : ℕ) := 8*w+3

theorem physical_input (xs ys : List Bool) (h : xs.length=ys.length) :
    run (price xs.length) (start xs ys)=
      ⟨.done (!(subtract xs ys false).2),xs,ys,[],[]⟩ := by
  let b := !(subtract xs ys false).2
  have hp := scan xs ys [] [] false h
  have hl := restore_left [] [] xs.reverse ys.reverse b
  have hr := restore_right xs [] [] ys.reverse b
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at hp hl hr
  rw [←h] at hr
  unfold price start
  rw [show 8*xs.length+3=(4*xs.length+1)+(2*xs.length+1)+(2*xs.length+1) by omega,
    run_add (4*xs.length+1+(2*xs.length+1)),run_add (4*xs.length+1),hp,hl,hr]

theorem physical_conditional (w x y : ℕ) :
    run (price w) (start (bits w x) (bits w y))=
      ⟨.done (conditional w x y).1.2,bits w x,bits w y,[],[]⟩ := by
  have e : (bits w x).length=(bits w y).length := by simp [bits_length]
  have h := physical_input (bits w x) (bits w y) e
  have hc := (ConditionalMachine.conditional_correct w x y).2.2.2.2
  have he := ConditionalMachine.encoded_correct (bits w x) (bits w y) e
  simp only [bits_length] at h he
  change ConditionalMachine.readOutput
    (ConditionalMachine.run (7*w+3)
      (ConditionalMachine.start (ConditionalMachine.interleave (bits w x) (bits w y)))).output=_ at hc
  rw [he] at hc
  rw [h,show (!(subtract (bits w x) (bits w y) false).2)=(conditional w x y).1.2
    from congrArg Prod.snd hc]

end Patience.Orders.Query.PreservedCompareMachine
