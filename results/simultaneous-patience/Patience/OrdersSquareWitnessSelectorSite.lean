module
public import Patience.OrdersSquareWitnessSelectorRefinement

/-! # One physical witness test, rejection transition, and exhaustion -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareWitnessSelector

def testBound (a : ℕ) : ℕ := (2*a+1)*(110*a+83)+6*a+5

def selectPrice (a : ℕ) : ℕ := testBound a + 6*a+7

def tested (m x y v : List K) (a : ℕ) (b : Bool) : Config :=
  { testReady m x y v with scan := RootScanMachine.finish m x y v (2*a+1) b }

def refused (m x y v : List K) : Config :=
  { testReady m x y v with
    phase := .advance
    scan := {RootScanMachine.ready m x y v 0 0 false with phase := .done} }

theorem test_witness {a : ℕ} (m x y v : Word a) :
    ∃ n≤testBound a,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)) =
      tested (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) a (squareWitness m x y v) := by
  obtain ⟨n,hn,en⟩ := RootScanMachine.rootRun_input m x y v
  rw [(Gates.rootRun_spec m x y v).1] at en
  obtain ⟨k,hk,ek⟩ := test_until_done n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
    (TernaryIterator.encode y) (TernaryIterator.encode v)) _ rfl en
  exact ⟨k,hk.trans hn,ek⟩

theorem accept_witness {a : ℕ} (m x y v : Word a) (h : squareWitness m x y v=true) :
    ∃ n≤selectPrice a,
      let z := run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v))
      z.phase=.done ∧ z.out=[true] ∧ candidate z=TernaryIterator.encode v := by
  obtain ⟨n,hn,en⟩ := test_witness m x y v
  rw [h] at en
  refine ⟨n+2,by unfold selectPrice; omega,?_⟩
  rw [run_add n 2,en]
  exact ⟨rfl,rfl,rfl⟩

theorem refuse_witness {a : ℕ} (m x y v : Word a) (h : squareWitness m x y v=false) :
    ∃ n≤testBound a+2*a+3,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)) =
      refused (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let vw := TernaryIterator.encode v
  obtain ⟨n,hn,en⟩ := test_witness m x y v
  rw [h] at en
  let u := tested mw xw yw vw a false
  let c := {testReady mw xw yw vw with scan := {RootScanMachine.ready mw xw yw vw 0 0 false with phase := .done}}
  have e : step u={setIndex c (List.replicate (2*a+1) ()) with phase := .clear} := rfl
  have hd := clear_index (List.replicate (2*a+1) ()) c
  rw [List.length_replicate] at hd
  refine ⟨n+1+(2*a+2),by omega,?_⟩
  rw [run_add (n+1) (2*a+2),run_add n 1,en]
  change run (2*a+2) (step u)=_
  rw [e,hd]
  rfl

def nextWord {a : ℕ} (u v : Word a) : Prop :=
  TernaryIterator.run (4*a+2) (TernaryIterator.start (TernaryIterator.encode u)) =
    ⟨.ready false,TernaryIterator.encode v,[]⟩

theorem reject_advance {a : ℕ} (m x y u v : Word a)
    (h : squareWitness m x y u=false) (hn : nextWord u v) :
    ∃ n≤selectPrice a,
      run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode u)) =
      testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let u' := TernaryIterator.encode u
  let v' := TernaryIterator.encode v
  obtain ⟨n,hn',en⟩ := refuse_witness m x y u h
  let c := refused mw xw yw u'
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

theorem reject_final {a : ℕ} (m x y v : Word a) (h : squareWitness m x y v=false)
    (hl : TernaryIterator.encode v=List.replicate a 2) :
    ∃ n≤selectPrice a,
      let z := run n (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v))
      z.phase=.done ∧ z.out=[false] := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let vw := TernaryIterator.encode v
  obtain ⟨n,hn,en⟩ := refuse_witness m x y v h
  let c := refused mw xw yw vw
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

end Patience.Orders.FieldSearch.SquareWitnessSelector
