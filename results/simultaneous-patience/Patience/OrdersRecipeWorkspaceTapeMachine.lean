module
public import Patience.OrdersRecipeLogMachine

/-! # Produce the literal buildLevels work-width tape
From the actual unary input-length and fixed-parameter exponent
tapes, reread the length once per exponent token, pushing one
physical width token per read. Both input tapes are restored.
Five fixed extra tokens account for the source's width slack.
-/
@[expose] public section
namespace Patience.Orders.Query.RecipeWorkspaceTapeMachine

open Patience.Orders.Binary

abbrev Tape := List Unit

inductive Phase
  | outer | saveOuter | inner | saveInner | emit | restoreInner | putInner
  | pad (left : Fin 6) | restoreOuter | putOuter | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 11 × Fin 6
  | .outer => (0,0)
  | .saveOuter => (1,0)
  | .inner => (2,0)
  | .saveInner => (3,0)
  | .emit => (4,0)
  | .restoreInner => (5,0)
  | .putInner => (6,0)
  | .pad k => (7,k)
  | .restoreOuter => (8,0)
  | .putOuter => (9,0)
  | .done => (10,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  ell : Tape
  rounds : Tape
  saveEll : Tape
  saveRounds : Tape
  width : Tape
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .outer =>
    match c.rounds with
    | [] => {c with pc := .pad 5}
    | _::xs => {c with pc := .saveOuter,rounds := xs}
  | .saveOuter => {c with pc := .inner,saveRounds := ()::c.saveRounds}
  | .inner =>
    match c.ell with
    | [] => {c with pc := .restoreInner}
    | _::xs => {c with pc := .saveInner,ell := xs}
  | .saveInner => {c with pc := .emit,saveEll := ()::c.saveEll}
  | .emit => {c with pc := .inner,width := ()::c.width}
  | .restoreInner =>
    match c.saveEll with
    | [] => {c with pc := .outer}
    | _::xs => {c with pc := .putInner,saveEll := xs}
  | .putInner => {c with pc := .restoreInner,ell := ()::c.ell}
  | .pad k =>
    if k.val=0 then {c with pc := .restoreOuter}
    else {c with pc := .pad ⟨k.val-1,by omega⟩,width := ()::c.width}
  | .restoreOuter =>
    match c.saveRounds with
    | [] => {c with pc := .done}
    | _::xs => {c with pc := .putOuter,saveRounds := xs}
  | .putOuter => {c with pc := .restoreOuter,rounds := ()::c.rounds}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem join {m n : ℕ} {c d e : Config} (h : run m c=d) (g : run n d=e) :
    run (m+n) c=e := by rw [run_add,h,g]

def start (ell rounds : Tape) : Config := ⟨.outer,ell,rounds,[],[],[]⟩

theorem scan_append (xs rs a b w : Tape) :
    run (3*xs.length+1) ⟨.inner,xs,rs,a,b,w⟩=
      ⟨.restoreInner,[],rs,List.replicate xs.length ()++a,b,List.replicate xs.length ()++w⟩ := by
  induction xs generalizing a w with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.inner,xs,rs,()::a,b,()::w⟩=_
    rw [ih]
    simp only [List.replicate_succ',List.append_assoc,List.singleton_append]

theorem restore_inner (xs rs a b w : Tape) :
    run (2*a.length+1) ⟨.restoreInner,xs,rs,a,b,w⟩=⟨.outer,List.replicate a.length ()++xs,rs,[],b,w⟩ := by
  induction a generalizing xs with
  | nil => rfl
  | cons x xs' ih =>
    rw [List.length_cons,show 2*(xs'.length+1)+1=2+(2*xs'.length+1) by omega,run_add]
    change run (2*xs'.length+1) ⟨.restoreInner,()::xs,rs,xs',b,w⟩=_
    rw [ih,List.replicate_succ',List.append_assoc,List.singleton_append]

theorem restore_outer (xs rs a b w : Tape) :
    run (2*b.length+1) ⟨.restoreOuter,xs,rs,a,b,w⟩=⟨.done,xs,List.replicate b.length ()++rs,a,[],w⟩ := by
  induction b generalizing rs with
  | nil => rfl
  | cons x xs' ih =>
    rw [List.length_cons,show 2*(xs'.length+1)+1=2+(2*xs'.length+1) by omega,run_add]
    change run (2*xs'.length+1) ⟨.restoreOuter,xs,()::rs,a,xs',w⟩=_
    rw [ih,List.replicate_succ',List.append_assoc,List.singleton_append]

theorem rounds (ell n : ℕ) (s w : Tape) :
    run (n*(5*ell+4)+1) ⟨.outer,List.replicate ell (),List.replicate n (),[],s,w⟩=
      ⟨.pad 5,List.replicate ell (),[],[],List.replicate n ()++s,List.replicate (n*ell) ()++w⟩ := by
  induction n generalizing s w with
  | zero => rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul]; rfl
  | succ n ih =>
    let u : Tape := List.replicate ell ()
    let tail : Tape := List.replicate n ()
    have e0 : run 2 ⟨.outer,u,()::tail,[],s,w⟩=⟨.inner,u,tail,[],()::s,w⟩ := rfl
    have e1 := scan_append u tail [] (()::s) w
    have e2 := restore_inner [] tail u (()::s) (u++w)
    simp only [u,List.length_replicate,List.append_nil] at e1 e2
    have e3 := ih (()::s) (u++w)
    have e4 := join (join (join e0 e1) e2) e3
    rw [show (n+1)*(5*ell+4)+1=2+(3*ell+1)+(2*ell+1)+(n*(5*ell+4)+1)
      by rw [Nat.succ_mul]; omega]
    have hn : List.replicate n () ++ ()::s=List.replicate (n+1) ()++s := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hn] at e4
    have hwidth : List.replicate (n*ell) ()++(u++w)=List.replicate ((n+1)*ell) ()++w := by
      rw [Nat.succ_mul,List.replicate_add,List.append_assoc]
    rw [hwidth] at e4
    simpa only [List.replicate_succ,u,tail] using e4

def price (ell n : ℕ) := n*(5*ell+6)+8

theorem input (ell n : ℕ) :
    run (price ell n) (start (List.replicate ell ()) (List.replicate n ()))=
      ⟨.done,List.replicate ell (),List.replicate n (),[],[],List.replicate (ell*n+5) ()⟩ := by
  let xs : Tape := List.replicate ell ()
  let rs : Tape := List.replicate n ()
  let w : Tape := List.replicate (n*ell+5) ()
  have h := rounds ell n [] []
  simp only [List.append_nil] at h
  have p : run 6 ⟨.pad 5,xs,[],[],rs,List.replicate (n*ell) ()⟩=
      ⟨.restoreOuter,xs,[],[],rs,w⟩ := by
    have e : run 6 ⟨.pad 5,xs,[],[],rs,List.replicate (n*ell) ()⟩=
        ⟨.restoreOuter,xs,[],[],rs,List.replicate 5 ()++List.replicate (n*ell) ()⟩ := rfl
    rw [←List.replicate_add,Nat.add_comm 5 (n*ell)] at e
    exact e
  have f := restore_outer xs [] [] rs w
  simp only [List.append_nil,rs,List.length_replicate] at f
  rw [show price ell n=n*(5*ell+4)+1+6+(2*n+1)
    by unfold price; rw [Nat.mul_add _ (5*ell) 6,Nat.mul_add _ (5*ell) 4]; omega]
  simpa only [start,xs,w,Nat.mul_comm n ell] using join (join h p) f

theorem literal_source_width (A ell : ℕ) :
    run (price ell (A+1)) (start (List.replicate ell ()) (List.replicate (A+1) ()))=
      ⟨.done,List.replicate ell (),List.replicate (A+1) (),[],[],
        List.replicate (initWidth A ell) ()⟩ :=
  input ell (A+1)

end Patience.Orders.Query.RecipeWorkspaceTapeMachine
