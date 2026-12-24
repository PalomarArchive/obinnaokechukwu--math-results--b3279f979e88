module
public import Patience.OrdersSplitFactorRowRefinement

/-! # Physical phase accounting for one factor candidate -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitFactorRowMachine

open SquareWitnessSelector (advanceLeft nextWord)

def productPrice (a : ℕ) : ℕ := (a+1)*(32*a+45)+5*a+5

def sitePrice (a b : ℕ) : ℕ := productPrice a+a+4*b+7

def noProduct {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) : Bool :=
  !(Gates.productRun w u v).1

def seen (w u v : List K) (a : ℕ) (acc b : Bool) : Config :=
  { testReady w u v acc with scan := ProductScanMachine.finish w u v (a+1) b }

def afterTest (w u v : List K) (acc b : Bool) : Config :=
  { testReady w u v acc with
    phase := .advance
    scan := {ProductScanMachine.ready w u v 0 0 b with phase := .done} }

def finish (w u v : List K) (acc b : Bool) : Config :=
  {afterTest w u v acc b with phase := .done, iter := .ready true, out := [acc]}

theorem test_product {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (acc : Bool) :
    ∃ n≤productPrice a,
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) acc) =
      seen (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) a acc (Gates.productRun w u v).1 := by
  obtain ⟨n,hn,en⟩ := ProductScanMachine.productRun_input hd w u v
  obtain ⟨k,hk,ek⟩ := test_until_done n (testReady (TernaryIterator.encode w)
    (TernaryIterator.encode u) (TernaryIterator.encode v) acc) _ rfl en
  exact ⟨k,hk.trans hn,ek⟩

theorem account_and_clean {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (acc : Bool) :
    ∃ n≤productPrice a+a+3,
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) acc) =
      afterTest (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) (acc && noProduct w u v) (Gates.productRun w u v).1 := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  let vs := TernaryIterator.encode v
  obtain ⟨n,hn,en⟩ := test_product hd w u v acc
  let b := (Gates.productRun w u v).1
  let p := acc && !b
  let s := seen ws us vs a acc b
  let c := afterTest ws us vs p b
  have es : step s={setIndex c (List.replicate (a+1) ()) with phase := .clear} := rfl
  have hc := clear_index (List.replicate (a+1) ()) c
  rw [List.length_replicate] at hc
  -- The completed product's own accumulator can be b, while the outer
  -- conjunction is p. The fixed restart below uses the same bank frame.
  refine ⟨n+1+(a+2),by omega,?_⟩
  rw [run_add (n+1) (a+2),run_add n 1,en]
  change run (a+2) (step s)=_
  rw [es,hc]
  rfl

theorem next_product {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v z : Word (a-d)) (acc : Bool) (hn : nextWord v z) :
    ∃ n≤sitePrice a (a-d),
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) acc) =
      testReady (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode z) (acc && noProduct w u v) := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  let vs := TernaryIterator.encode v
  let zs := TernaryIterator.encode z
  let p := acc && noProduct w u v
  obtain ⟨n,hn',en⟩ := account_and_clean hd w u v acc
  let c := afterTest ws us vs p (Gates.productRun w u v).1
  have hp : advanceLeft (iterView c)=4*(a-d)+2 := by
    change 4*vs.length+2*0+2=_
    rw [show vs.length=a-d from TernaryIterator.encode_length v]
  have he : run (4*(a-d)+2) c=iterWrite c ⟨.ready false,zs,[]⟩ :=
    advance_run (4*(a-d)+2) c _ rfl hp hn
  refine ⟨n+(4*(a-d)+2)+1,by unfold sitePrice; omega,?_⟩
  rw [run_add (n+(4*(a-d)+2)) 1,run_add n (4*(a-d)+2),en]
  change run 1 (run (4*(a-d)+2) c)=_
  rw [he]
  rfl

theorem final_product {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (acc : Bool) (hl : TernaryIterator.encode v=List.replicate (a-d) 2) :
    ∃ n≤sitePrice a (a-d),
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) acc) =
      finish (TernaryIterator.encode w) (TernaryIterator.encode u)
        (List.replicate (a-d) 0) (acc && noProduct w u v) (Gates.productRun w u v).1 := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  let vs := TernaryIterator.encode v
  let p := acc && noProduct w u v
  obtain ⟨n,hn,en⟩ := account_and_clean hd w u v acc
  let c := afterTest ws us vs p (Gates.productRun w u v).1
  have hp : advanceLeft (iterView c)=4*(a-d)+2 := by
    change 4*vs.length+2*0+2=_
    rw [show vs.length=a-d from TernaryIterator.encode_length v]
  have ht : TernaryIterator.run (4*(a-d)+2) (iterView c)=⟨.ready true,List.replicate (a-d) 0,[]⟩ := by
    change TernaryIterator.run (4*(a-d)+2) (TernaryIterator.start (TernaryIterator.encode v))=_
    rw [hl,TernaryIterator.terminal_run]
  have he := advance_run (4*(a-d)+2) c _ rfl hp ht
  refine ⟨n+(4*(a-d)+2)+2,by unfold sitePrice; omega,?_⟩
  rw [run_add (n+(4*(a-d)+2)) 2,run_add n (4*(a-d)+2),en]
  change run 2 (run (4*(a-d)+2) c)=_
  rw [he]
  rfl

end Patience.Orders.FieldSearch.SplitFactorRowMachine
