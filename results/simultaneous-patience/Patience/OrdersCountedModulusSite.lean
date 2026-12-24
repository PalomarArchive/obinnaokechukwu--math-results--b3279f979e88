module
public import Patience.OrdersCountedModulusRefinement

/-! # One actual exhaustive testRun candidate and its rejection/acceptance -/
@[expose] public section
namespace Patience.Orders.FieldSearch.CountedModulusMachine

open SquareWitnessSelector (advanceLeft)

def testBound (a : ℕ) : ℕ := a*ModulusDegreeMachine.degreePrice a+5*a+4

def selectPrice (a : ℕ) : ℕ := testBound a+5*a+6

def tested (v : List K) (a : ℕ) (b : Bool) : Config :=
  { testReady v with scan := ModulusDegreeMachine.finish v a b }

def refused (v : List K) : Config :=
  { testReady v with
    phase := .advance
    scan := {ModulusDegreeMachine.ready v 0 0 false with phase := .done} }

theorem test_candidate {a : ℕ} (v : Word a) :
    ∃ n ≤ testBound a,
      run n (testReady (TernaryIterator.encode v)) =
      tested (TernaryIterator.encode v) a ((Gates.testRun v).1) := by
  obtain ⟨n,hn,en⟩ := ModulusDegreeMachine.testRun_input v
  obtain ⟨k,hk,ek⟩ := test_until_done n (testReady (TernaryIterator.encode v)) _ rfl en
  exact ⟨k,hk.trans hn,ek⟩

theorem accept_candidate {a : ℕ} (v : Word a) (h : (Gates.testRun v).1=true) :
    ∃ n≤selectPrice a,
      let z := run n (testReady (TernaryIterator.encode v))
      z.phase=.done ∧ z.out=[true] ∧ candidate z=TernaryIterator.encode v := by
  obtain ⟨n,hn,en⟩ := test_candidate v
  rw [h] at en
  refine ⟨n+2,by unfold selectPrice; omega,?_⟩
  rw [run_add n 2,en]
  exact ⟨rfl,rfl,rfl⟩

theorem refuse_candidate {a : ℕ} (v : Word a) (h : (Gates.testRun v).1=false) :
    ∃ n ≤ testBound a+a+2,
      run n (testReady (TernaryIterator.encode v)) =
      refused (TernaryIterator.encode v) := by
  let vw := TernaryIterator.encode v
  obtain ⟨n,hn,en⟩ := test_candidate v
  rw [h] at en
  let u := tested vw a false
  let c := {testReady vw with scan := {ModulusDegreeMachine.ready vw 0 0 false with phase := .done}}
  have e : step u={setIndex c (List.replicate a ()) with phase := .clear} := rfl
  have hd := clear_index (List.replicate a ()) c
  rw [List.length_replicate] at hd
  refine ⟨n+1+(a+1),by omega,?_⟩
  rw [run_add (n+1) (a+1),run_add n 1,en]
  change run (a+1) (step u)=_
  rw [e,hd]
  rfl

def nextWord {a : ℕ} (u v : Word a) : Prop :=
  TernaryIterator.run (4*a+2) (TernaryIterator.start (TernaryIterator.encode u)) =
    ⟨.ready false,TernaryIterator.encode v,[]⟩

theorem reject_advance {a : ℕ} (u v : Word a)
    (h : (Gates.testRun u).1=false) (hn : nextWord u v) :
    ∃ n≤selectPrice a,
      run n (testReady (TernaryIterator.encode u)) =
      testReady (TernaryIterator.encode v) := by
  let u' := TernaryIterator.encode u
  let v' := TernaryIterator.encode v
  obtain ⟨n,hn',en⟩ := refuse_candidate u h
  let c := refused u'
  have hp : advanceLeft (iterView c)=4*a+2 := by
    change 4*u'.length+2*0+2=_
    rw [show u'.length=a from TernaryIterator.encode_length u]
  have he : run (4*a+2) c=iterWrite c ⟨.ready false,v',[]⟩ :=
    advance_run (4*a+2) c _ rfl hp hn
  refine ⟨n+(4*a+2)+1,by unfold selectPrice; omega,?_⟩
  rw [run_add (n+(4*a+2)) 1,run_add n (4*a+2),en]
  change run 1 (run (4*a+2) c)=_
  rw [he]
  rfl

theorem reject_final {a : ℕ} (v : Word a) (h : (Gates.testRun v).1=false)
    (hl : TernaryIterator.encode v=List.replicate a 2) :
    ∃ n≤selectPrice a,
      let z := run n (testReady (TernaryIterator.encode v))
      z.phase=.done ∧ z.out=[false] := by
  let vw := TernaryIterator.encode v
  obtain ⟨n,hn,en⟩ := refuse_candidate v h
  let c := refused vw
  have hp : advanceLeft (iterView c)=4*a+2 := by
    change 4*vw.length+2*0+2=_
    rw [show vw.length=a from TernaryIterator.encode_length v]
  have ht : TernaryIterator.run (4*a+2) (iterView c)=⟨.ready true,List.replicate a 0,[]⟩ := by
    change TernaryIterator.run (4*a+2) (TernaryIterator.start (TernaryIterator.encode v))=_
    rw [hl,TernaryIterator.terminal_run]
  have he := advance_run (4*a+2) c _ rfl hp ht
  refine ⟨n+(4*a+2)+2,by unfold selectPrice; omega,?_⟩
  rw [run_add (n+(4*a+2)) 2,run_add n (4*a+2),en]
  change let z := run 2 (run (4*a+2) c); z.phase=.done ∧ z.out=[false]
  rw [he]
  exact ⟨rfl,rfl⟩

end Patience.Orders.FieldSearch.CountedModulusMachine
