module
public import Patience.OrdersSqrtRearmMachine

/-! # Physical root-loop initialization from the raw radicand width
The input scan creates one unary source token per stored bit. It also
writes the required high zero padding, the all-zero initial root, and
the initial onehot at the last position of the raw input's width.
Every low bit and marker is restored into its padded physical word.
-/
@[expose] public section
namespace Patience.Orders.Query.SqrtInitMachine

open Patience.Orders.Binary

abbrev Word := List Bool

inductive Phase
  | take | save (b : Bool) | lowHot | padA | padHot | padR1 | padR2 | count
  | finalA | finalHot | finalR | restoreA | putA (b : Bool) | restoreHot | putHot (b : Bool) | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 16 × Bool
  | .take => (0,false)
  | .save b => (1,b)
  | .lowHot => (2,false)
  | .padA => (3,false)
  | .padHot => (4,false)
  | .padR1 => (5,false)
  | .padR2 => (6,false)
  | .count => (7,false)
  | .finalA => (8,false)
  | .finalHot => (9,false)
  | .finalR => (10,false)
  | .restoreA => (11,false)
  | .putA b => (12,b)
  | .restoreHot => (13,false)
  | .putHot b => (14,b)
  | .done => (15,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  raw : Word
  revA : Word
  revHot : Word
  arg : Word
  hot : Word
  root : Word
  todo : List Unit
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .take =>
    match c.raw with
    | [] => {c with pc := .finalA}
    | x::xs => {c with pc := .save x,raw := xs}
  | .save x => {c with pc := .lowHot,revA := x::c.revA}
  | .lowHot => {c with pc := .padA,revHot := c.raw.isEmpty::c.revHot}
  | .padA => {c with pc := .padHot,arg := false::c.arg}
  | .padHot => {c with pc := .padR1,hot := false::c.hot}
  | .padR1 => {c with pc := .padR2,root := false::c.root}
  | .padR2 => {c with pc := .count,root := false::c.root}
  | .count => {c with pc := .take,todo := ()::c.todo}
  | .finalA => {c with pc := .finalHot,arg := false::c.arg}
  | .finalHot => {c with pc := .finalR,hot := false::c.hot}
  | .finalR => {c with pc := .restoreA,root := false::c.root}
  | .restoreA =>
    match c.revA with
    | [] => {c with pc := .restoreHot}
    | x::xs => {c with pc := .putA x,revA := xs}
  | .putA x => {c with pc := .restoreA,arg := x::c.arg}
  | .restoreHot =>
    match c.revHot with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .putHot x,revHot := xs}
  | .putHot x => {c with pc := .restoreHot,hot := x::c.hot}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem join {n k : ℕ} {c d e : Config} (h : run n c=d) (g : run k d=e) :
    run (n+k) c=e := by rw [run_add,h,g]

def start (xs : Word) : Config := ⟨.take,xs,[],[],[],[],[],[]⟩

def marker : Word → Word
  | [] => []
  | _::xs => xs.isEmpty::marker xs

theorem marker_length (xs : Word) : (marker xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [marker,ih]

theorem scan (c : Config) (xs : Word) :
    run (8*xs.length+1) {c with pc := .take,raw := xs}=
      { c with
        pc := .finalA
        raw := []
        revA := xs.reverse++c.revA
        revHot := (marker xs).reverse++c.revHot
        arg := List.replicate xs.length false++c.arg
        hot := List.replicate xs.length false++c.hot
        root := List.replicate (2*xs.length) false++c.root
        todo := List.replicate xs.length ()++c.todo } := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 8*(xs.length+1)+1=8+(8*xs.length+1) by omega,run_add]
    let d : Config := { c with
      pc := .take
      raw := xs
      revA := x::c.revA
      revHot := xs.isEmpty::c.revHot
      arg := false::c.arg
      hot := false::c.hot
      root := false::false::c.root
      todo := ()::c.todo }
    change run (8*xs.length+1) d=_
    have he := ih d
    change run (8*xs.length+1) d=_ at he
    rw [he]
    simp only [d,marker,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 2*(xs.length+1)=2*xs.length+2 by omega]
    simp only [List.replicate_succ',List.append_assoc,List.singleton_append]
    rfl

theorem restore_rad (c : Config) (xs : Word) :
    run (2*xs.length+1) {c with pc := .restoreA,revA := xs}=
      {c with pc := .restoreHot,revA := [],arg := xs.reverse++c.arg} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with arg := x::c.arg} with pc := .restoreA,revA := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_hot (c : Config) (xs : Word) :
    run (2*xs.length+1) {c with pc := .restoreHot,revHot := xs}=
      {c with pc := .done,revHot := [],hot := xs.reverse++c.hot} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with hot := x::c.hot} with pc := .restoreHot,revHot := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem input (xs : Word) :
    run (12*xs.length+6) (start xs)=
      ⟨.done,[],[],[],xs++List.replicate (xs.length+1) false,
        marker xs++List.replicate (xs.length+1) false,List.replicate (2*xs.length+1) false,
        List.replicate xs.length ()⟩ := by
  let Z := List.replicate xs.length false
  let K := List.replicate (2*xs.length) false
  let T := List.replicate xs.length ()
  let c : Config := ⟨.take,xs,[],[],[],[],[],[]⟩
  have h0 := scan c xs
  have h0' : run (8*xs.length+1) (start xs)=
      ⟨.finalA,[],xs.reverse,(marker xs).reverse,Z,Z,K,T⟩ := by
    simpa only [c,start,List.append_nil] using h0
  have h1 : run 3 ⟨.finalA,[],xs.reverse,(marker xs).reverse,Z,Z,K,T⟩=
      ⟨.restoreA,[],xs.reverse,(marker xs).reverse,false::Z,false::Z,false::K,T⟩ := rfl
  have h2 := restore_rad ⟨.restoreA,[],xs.reverse,(marker xs).reverse,false::Z,false::Z,false::K,T⟩ xs.reverse
  have h3 := restore_hot ⟨.restoreHot,[],[],(marker xs).reverse,xs++false::Z,false::Z,false::K,T⟩
    (marker xs).reverse
  simp only [List.length_reverse,List.reverse_reverse,marker_length] at h2 h3
  rw [show 12*xs.length+6=8*xs.length+1+3+(2*xs.length+1)+(2*xs.length+1) by omega]
  simpa only [Z,K,T,List.replicate_succ] using join (join (join h0' h1) h2) h3

end Patience.Orders.Query.SqrtInitMachine
