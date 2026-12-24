module
public import Patience.OrdersSquareOuterRefinement

/-! # Physical testing, acceptance and rejection of one outer y -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareOuterMachine

open SquareWitnessSelector (advanceLeft innerEnd nextWord)

def firstInner {a : ℕ} (m x y : Word a) : Option (Word a) :=
  (words a).find? (squareWitness m x y)

def accepted {a : ℕ} (m x y : Word a) : Bool :=
  (words a).any (squareWitness m x y)

theorem accepted_eq {a : ℕ} (m x y : Word a) : accepted m x y=(firstInner m x y).isSome :=
  List.isSome_find?.symm

def innerBound (a : ℕ) : ℕ := 5*a+2+3^a*SquareWitnessSelector.selectPrice a

def outerPrice (a : ℕ) : ℕ := innerBound a+5*a+6

def tested (m x y : List K) (a : ℕ) (v : Option (List K)) : Config :=
  {testReady m x y with inner := innerEnd m x y a v}

def refused (m x y : List K) : Config :=
  { testReady m x y with
    phase := .advance
    inner := {innerEnd m x y 0 none with out := []} }

theorem test_candidate {a : ℕ} (m x y : Word a) :
    ∃ n ≤ innerBound a,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y)) =
      tested (TernaryIterator.encode m) (TernaryIterator.encode x) (TernaryIterator.encode y) a
        ((firstInner m x y).map TernaryIterator.encode) := by
  obtain ⟨n,hn,en⟩ := SquareWitnessSelector.select_inner_frame m x y
  obtain ⟨k,hk,ek⟩ := test_until_done n (testReady (TernaryIterator.encode m)
    (TernaryIterator.encode x) (TernaryIterator.encode y)) _ rfl en
  exact ⟨k,hk.trans hn,ek⟩

theorem accept_candidate {a : ℕ} (m x y v : Word a) (h : firstInner m x y=some v) :
    ∃ n≤outerPrice a,
      let z := run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y))
      z.phase=.done ∧ z.out=[true] ∧ candidate z=TernaryIterator.encode y ∧
        witness z=TernaryIterator.encode v := by
  obtain ⟨n,hn,en⟩ := test_candidate m x y
  rw [h] at en
  refine ⟨n+2,by unfold outerPrice; omega,?_⟩
  rw [run_add n 2,en]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem refuse_candidate {a : ℕ} (m x y : Word a) (h : firstInner m x y=none) :
    ∃ n ≤ innerBound a+a+2,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y)) =
      refused (TernaryIterator.encode m) (TernaryIterator.encode x) (TernaryIterator.encode y) := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  obtain ⟨n,hn,en⟩ := test_candidate m x y
  rw [h] at en
  let u := tested mw xw yw a none
  let c := refused mw xw yw
  have e : step u={setWitness c (List.replicate a 0) with phase := .clear} := rfl
  have hd := clear_witness (List.replicate a 0) c
  rw [List.length_replicate] at hd
  refine ⟨n+1+(a+1),by omega,?_⟩
  rw [run_add (n+1) (a+1),run_add n 1,en]
  change run (a+1) (step u)=_
  rw [e,hd]
  rfl

theorem reject_advance {a : ℕ} (m x y z : Word a)
    (h : firstInner m x y=none) (hn : nextWord y z) :
    ∃ n≤outerPrice a,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y)) =
      testReady (TernaryIterator.encode m) (TernaryIterator.encode x) (TernaryIterator.encode z) := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let zw := TernaryIterator.encode z
  obtain ⟨n,hn',en⟩ := refuse_candidate m x y h
  let c := refused mw xw yw
  have hp : advanceLeft (iterView c)=4*a+2 := by
    change 4*yw.length+2*0+2=_
    rw [show yw.length=a from TernaryIterator.encode_length y]
  have he : run (4*a+2) c=iterWrite c ⟨.ready false,zw,[]⟩ :=
    advance_run (4*a+2) c _ rfl hp hn
  refine ⟨n+(4*a+2)+1,by unfold outerPrice; omega,?_⟩
  rw [run_add (n+(4*a+2)) 1,run_add n (4*a+2),en]
  change run 1 (run (4*a+2) c)=_
  rw [he]
  rfl

theorem reject_final {a : ℕ} (m x y : Word a) (h : firstInner m x y=none)
    (hl : TernaryIterator.encode y=List.replicate a 2) :
    ∃ n≤outerPrice a,
      let z := run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y))
      z.phase=.done ∧ z.out=[false] := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  obtain ⟨n,hn,en⟩ := refuse_candidate m x y h
  let c := refused mw xw yw
  have hp : advanceLeft (iterView c)=4*a+2 := by
    change 4*yw.length+2*0+2=_
    rw [show yw.length=a from TernaryIterator.encode_length y]
  have ht : TernaryIterator.run (4*a+2) (iterView c)=⟨.ready true,List.replicate a 0,[]⟩ := by
    change TernaryIterator.run (4*a+2) (TernaryIterator.start (TernaryIterator.encode y))=_
    rw [hl,TernaryIterator.terminal_run]
  have he := advance_run (4*a+2) c _ rfl hp ht
  refine ⟨n+(4*a+2)+2,by unfold outerPrice; omega,?_⟩
  rw [run_add (n+(4*a+2)) 2,run_add n (4*a+2),en]
  change let z := run 2 (run (4*a+2) c); z.phase=.done ∧ z.out=[false]
  rw [he]
  exact ⟨rfl,rfl⟩

end Patience.Orders.FieldSearch.SquareOuterMachine
