module
public import Patience.OrdersTernaryIteratorWords

/-! # Finite-state coefficient lookup by unary-guided stack traversal

The input word is a low-to-high coefficient stack over the three-symbol
alphabet ZMod 3. Another input stack holds one unary symbol per index
unit. Skipped symbols physically move to scratch and back; the desired
coefficient is read without removal. Empty-word tests distinguish a
monic leading coefficient from an index that overshoots it. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryLookupMachine

inductive Control where
  | seek (monic : Bool)
  | skip (monic : Bool)
  | save (monic : Bool) (x : K)
  | peek (monic : Bool)
  | discardIndex
  | restore (answer : K)
  | putBack (answer x : K)
  | emit (answer : K)
  | done
deriving DecidableEq, Repr

def controlCode : Control → Fin 9 × Bool × K × K
  | .seek m => (0,m,0,0)
  | .skip m => (1,m,0,0)
  | .save m x => (2,m,x,0)
  | .peek m => (3,m,0,0)
  | .discardIndex => (4,false,0,0)
  | .restore x => (5,false,x,0)
  | .putBack x y => (6,false,x,y)
  | .emit x => (7,false,x,0)
  | .done => (8,false,0,0)

theorem controlCode_injective : Function.Injective controlCode := by
  intro a b he
  cases a <;> cases b <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  word : List K
  index : List Unit
  work : List K
  output : List K
deriving DecidableEq, Repr

/-- Each transition accesses at most one top stack symbol or pushes one
symbol. The only lookahead is a single top symbol of the word stack. -/
def step (c : Config) : Config :=
  match c.pc with
  | .seek m =>
    match c.index with
    | [] => {c with pc := .peek m}
    | _::is => {c with pc := .skip m, index := is}
  | .skip m =>
    match c.word with
    | [] => {c with pc := .discardIndex}
    | x::xs => {c with pc := .save m x, word := xs}
  | .save m x => {c with pc := .seek m, work := x::c.work}
  | .peek m =>
    match c.word with
    | [] => {c with pc := .restore (if m then 1 else 0)}
    | x::_ => {c with pc := .restore x}
  | .discardIndex =>
    match c.index with
    | [] => {c with pc := .restore 0}
    | _::is => {c with index := is}
  | .restore a =>
    match c.work with
    | [] => {c with pc := .emit a}
    | x::xs => {c with pc := .putBack a x, work := xs}
  | .putBack a x => {c with pc := .restore a, word := x::c.word}
  | .emit a => {c with pc := .done, output := a::c.output}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

theorem join {m n : ℕ} {c d e : Config} (h : run m c=d) (h' : run n d=e) :
    run (m+n) c=e := by rw [run_add,h,h']

def unary (i : ℕ) : List Unit := List.replicate i ()

def start (monic : Bool) (word : List K) (index : List Unit) : Config :=
  ⟨.seek monic,word,index,[],[]⟩

theorem scan (pre tail work out : List K) (index : List Unit) (monic : Bool) :
    run (3*pre.length) ⟨.seek monic,pre++tail,unary pre.length++index,work,out⟩ =
      ⟨.seek monic,tail,index,pre.reverse++work,out⟩ := by
  induction pre generalizing work with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)=3+3*xs.length by omega,run_add]
    change run (3*xs.length) ⟨.seek monic,xs++tail,unary xs.length++index,x::work,out⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem discard (word work out : List K) (index : List Unit) :
    run (index.length+1) ⟨.discardIndex,word,index,work,out⟩ =
      ⟨.restore 0,word,[],work,out⟩ := by
  induction index with
  | nil => rfl
  | cons i is ih =>
    change run (is.length+1) ⟨.discardIndex,word,is,work,out⟩=_
    exact ih

theorem restore (word work out : List K) (a : K) :
    run (2*work.length+2) ⟨.restore a,word,[],work,out⟩ =
      ⟨.done,work.reverse++word,[],[],a::out⟩ := by
  induction work generalizing word with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+2=2+(2*xs.length+2) by omega,run_add]
    change run (2*xs.length+2) ⟨.restore a,x::word,[],xs,out⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

end Patience.Orders.FieldSearch.TernaryLookupMachine
