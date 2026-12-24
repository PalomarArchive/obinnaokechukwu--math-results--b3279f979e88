module
public import Patience.OrdersTernaryConvolutionInput

/-! # Restorative physical fanout for an already encoded word

The machine scans a word onto scratch and pops the scratch to restore
the original order, at the same time supplying one or two copies. No
transition copies, reverses, or transfers an unbounded stack. -/
@[expose] public section
namespace Patience.Orders.StackFanoutMachine

inductive PC (A : Type) where
  | scan
  | save (x : A)
  | restore
  | replace (x : A)
  | first (x : A)
  | second (x : A)
  | done
deriving DecidableEq, Repr

def pcCode {A : Type} : PC A → Fin 7 × Option A
  | .scan => (0,none)
  | .save x => (1,some x)
  | .restore => (2,none)
  | .replace x => (3,some x)
  | .first x => (4,some x)
  | .second x => (5,some x)
  | .done => (6,none)

theorem pcCode_injective {A : Type} : Function.Injective (pcCode (A:=A)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [pcCode,Prod.ext_iff]

instance {A : Type} [Finite A] : Finite (PC A) := Finite.of_injective pcCode pcCode_injective

structure Config (A : Type) where
  pc : PC A
  twice : Bool
  source : List A
  scratch : List A
  copyA : List A
  copyB : List A
deriving DecidableEq, Repr

def step {A : Type} (c : Config A) : Config A :=
  match c.pc with
  | .scan =>
    match c.source with
    | [] => { c with pc := .restore }
    | x::xs => { c with pc := .save x, source := xs }
  | .save x => { c with pc := .scan, scratch := x::c.scratch }
  | .restore =>
    match c.scratch with
    | [] => { c with pc := .done }
    | x::xs => { c with pc := .replace x, scratch := xs }
  | .replace x => { c with pc := .first x, source := x::c.source }
  | .first x => { c with pc := if c.twice then .second x else .restore, copyA := x::c.copyA }
  | .second x => { c with pc := .restore, copyB := x::c.copyB }
  | .done => c

def run {A : Type} : ℕ → Config A → Config A
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add {A : Type} (m n : ℕ) (c : Config A) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start {A : Type} (twice : Bool) (xs : List A) : Config A :=
  ⟨.scan,twice,xs,[],[],[]⟩

theorem scan_run {A : Type} (xs ws ys zs : List A) (b : Bool) :
    run (2*xs.length+1) ⟨.scan,b,xs,ws,ys,zs⟩ =
      ⟨.restore,b,[],xs.reverse++ws,ys,zs⟩ := by
  induction xs generalizing ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.scan,b,xs,x::ws,ys,zs⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem restore_single {A : Type} (ws xs ys zs : List A) :
    run (3*ws.length+1) ⟨.restore,false,xs,ws,ys,zs⟩ =
      ⟨.done,false,ws.reverse++xs,[],ws.reverse++ys,zs⟩ := by
  induction ws generalizing xs ys with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons,show 3*(ws.length+1)+1=3+(3*ws.length+1) by omega,run_add]
    change run (3*ws.length+1) ⟨.restore,false,w::xs,ws,w::ys,zs⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem restore_double {A : Type} (ws xs ys zs : List A) :
    run (4*ws.length+1) ⟨.restore,true,xs,ws,ys,zs⟩ =
      ⟨.done,true,ws.reverse++xs,[],ws.reverse++ys,ws.reverse++zs⟩ := by
  induction ws generalizing xs ys zs with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons,show 4*(ws.length+1)+1=4+(4*ws.length+1) by omega,run_add]
    change run (4*ws.length+1) ⟨.restore,true,w::xs,ws,w::ys,w::zs⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem fanout_single {A : Type} (xs : List A) :
    run (5*xs.length+2) (start false xs) = ⟨.done,false,xs,[],xs,[]⟩ := by
  rw [show 5*xs.length+2=(2*xs.length+1)+(3*xs.length+1) by omega,run_add,start,scan_run]
  have e := restore_single xs.reverse [] [] []
  simp only [List.length_reverse,List.append_nil,List.reverse_reverse] at e
  simpa only [List.append_nil] using e

theorem fanout_double {A : Type} (xs : List A) :
    run (6*xs.length+2) (start true xs) = ⟨.done,true,xs,[],xs,xs⟩ := by
  rw [show 6*xs.length+2=(2*xs.length+1)+(4*xs.length+1) by omega,run_add,start,scan_run]
  have e := restore_double xs.reverse [] [] []
  simp only [List.length_reverse,List.append_nil,List.reverse_reverse] at e
  simpa only [List.append_nil] using e

end Patience.Orders.StackFanoutMachine
