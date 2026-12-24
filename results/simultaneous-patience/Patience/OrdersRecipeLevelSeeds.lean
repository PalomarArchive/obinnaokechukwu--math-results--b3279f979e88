module
public import Patience.OrdersRecipeLevelsMachine

/-! # Physical zero seeds and encoding of a unary length
Width tokens create three zero banks while preserving a real width
tape. A separate machine converts the unary length to the specified
fixed-width word by actual metered increments and residual pops.
-/
@[expose] public section
namespace Patience.Orders.Query.RecipeZeroSeedsMachine

inductive Phase | read | count | write0 | write1 | write2 | done
deriving DecidableEq, Repr, Fintype

structure Config where
  pc : Phase
  raw : List Unit
  width : List Unit
  zero0 : List Bool
  zero1 : List Bool
  zero2 : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.raw with
    | [] => {c with pc := .done}
    | _::xs => {c with pc := .count,raw := xs}
  | .count => {c with pc := .write0,width := ()::c.width}
  | .write0 => {c with pc := .write1,zero0 := false::c.zero0}
  | .write1 => {c with pc := .write2,zero1 := false::c.zero1}
  | .write2 => {c with pc := .read,zero2 := false::c.zero2}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (w : List Unit) : Config := ⟨.read,w,[],[],[],[]⟩

theorem scan (w : List Unit) (c : Config) :
    run (5*w.length+1) {c with pc := .read,raw := w}=
      { c with
        pc := .done
        raw := []
        width := List.replicate w.length ()++c.width
        zero0 := List.replicate w.length false++c.zero0
        zero1 := List.replicate w.length false++c.zero1
        zero2 := List.replicate w.length false++c.zero2 } := by
  induction w generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 5*(xs.length+1)+1=5+(5*xs.length+1) by omega,run_add]
    let d := { c with
      width := ()::c.width
      zero0 := false::c.zero0
      zero1 := false::c.zero1
      zero2 := false::c.zero2 }
    change run (5*xs.length+1) {d with pc := .read,raw := xs}=_
    rw [ih d]
    simp only [d,List.replicate_succ',List.append_assoc,List.singleton_append]

theorem input (w : ℕ) :
    run (5*w+1) (start (List.replicate w ()))=
      ⟨.done,[],List.replicate w (),List.replicate w false,List.replicate w false,List.replicate w false⟩ := by
  have h := scan (List.replicate w ()) ⟨.read,[],[],[],[],[]⟩
  simpa only [start,List.length_replicate,List.append_nil] using h

end Patience.Orders.Query.RecipeZeroSeedsMachine

namespace Patience.Orders.Query.RecipeUnaryValueMachine

open Patience.Orders.Binary

abbrev Word := List Bool

inductive Config
  | ready (todo : List Unit) (value : Word)
  | incr (todo : List Unit) (c : CapArithmeticMachine.Config)
  | clearOld (todo : List Unit) (value old one : Word)
  | clearOne (todo : List Unit) (value one : Word)
  | done (value : Word)
deriving DecidableEq, Repr

abbrev Control := CapArithmeticMachine.Control ⊕ Fin 4

def control : Config → Control
  | .incr _ c => .inl (CapArithmeticMachine.control c)
  | .ready .. => .inr 0
  | .clearOld .. => .inr 1
  | .clearOne .. => .inr 2
  | .done .. => .inr 3

def step : Config → Config
  | .ready todo v =>
    match todo with
    | [] => .done v
    | _::ts => .incr ts (CapArithmeticMachine.start .add1 v)
  | .incr ts c =>
    match c with
    | .done ⟨old,one,[],[],out⟩ => .clearOld ts out old one
    | _ => .incr ts (CapArithmeticMachine.step c)
  | .clearOld ts v old one =>
    match old with
    | [] => .clearOne ts v one
    | _::xs => .clearOld ts v xs one
  | .clearOne ts v one =>
    match one with
    | [] => .ready ts v
    | _::xs => .clearOne ts v xs
  | .done v => .done v

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

def incrementDone (c : CapArithmeticMachine.Config) : Prop := ∃ r, c=.done r

theorem incr_stable (c : CapArithmeticMachine.Config) (h : incrementDone c) (n : ℕ) :
    CapArithmeticMachine.run n c=c := by
  obtain ⟨r,h⟩ := h
  subst c
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem incr_lift (ts : List Unit) (n : ℕ) (q z : CapArithmeticMachine.Config)
    (h : CapArithmeticMachine.run n q=z) : Within n (.incr ts q) (.incr ts z) := by
  induction n generalizing q with
  | zero =>
    change q=z at h
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases he : incrementDone q
    · rw [incr_stable _ he] at h
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,e⟩ := ih (CapArithmeticMachine.step q) h
      have hs : step (.incr ts q)=.incr ts (CapArithmeticMachine.step q) := by
        cases q <;> first | rfl | exact False.elim (he ⟨_,rfl⟩)
      exact ⟨k+1,by omega,by simpa only [run,hs] using e⟩

theorem clear_old (ts : List Unit) (x old one : Word) :
    run (old.length+1) (.clearOld ts x old one)=.clearOne ts x one := by
  induction old with
  | nil => rfl
  | cons b bs ih => exact ih

theorem clear_one (ts : List Unit) (x one : Word) :
    run (one.length+1) (.clearOne ts x one)=.ready ts x := by
  induction one with
  | nil => rfl
  | cons b bs ih => exact ih

theorem physical_step {w a : ℕ} (h : a+1<2^w) (ts : List Unit) :
    Within (28*w+17) (.ready (()::ts) (bits w a))
      (.ready ts (bits w (a+1))) := by
  let old := bits w a
  let out := bits w (a+1)
  let b := bits w 1
  have e0 : step (.ready (()::ts) old)=.incr ts (CapArithmeticMachine.start .add1 old) := rfl
  obtain ⟨k,hk,e⟩ := CapArithmeticMachine.physical_add1 h
  obtain ⟨j,hj,he⟩ := incr_lift ts k _ _ e
  have h1 : Within (26*w+13) (.incr ts (CapArithmeticMachine.start .add1 old))
      (.incr ts (.done ⟨old,b,[],[],out⟩)) := ⟨j,hj.trans hk,he⟩
  have e1 : step (.incr ts (.done ⟨old,b,[],[],out⟩))=.clearOld ts out old b := rfl
  have h2 := clear_old ts out old b
  have h3 := clear_one ts out b
  simp only [old,b,bits_length] at h2 h3
  have hh := join (join (join (join (one e0) h1) (one e1))
    (show Within (w+1) _ _ from ⟨w+1,le_rfl,h2⟩))
    (show Within (w+1) _ _ from ⟨w+1,le_rfl,h3⟩)
  simpa only [show 1+(26*w+13)+1+(w+1)+(w+1)=28*w+17 by omega] using hh

theorem input {w a n : ℕ} (hf : a+n<2^w) :
    Within (n*(28*w+17)+1) (.ready (List.replicate n ()) (bits w a)) (.done (bits w (a+n))) := by
  induction n generalizing a with
  | zero =>
    simpa only [List.replicate_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
      using (show Within 1 (.ready [] (bits w a)) (.done (bits w a)) from one rfl)
  | succ n ih =>
    have h0 : a+1<2^w := by omega
    have h1 : a+1+n<2^w := by omega
    have h := join (physical_step h0 (List.replicate n ())) (ih h1)
    rw [show (n+1)*(28*w+17)+1=(28*w+17)+(n*(28*w+17)+1) by rw [Nat.succ_mul]; omega]
    simpa only [List.replicate_succ,show a+1+n=a+(n+1) by omega] using h

end Patience.Orders.Query.RecipeUnaryValueMachine
