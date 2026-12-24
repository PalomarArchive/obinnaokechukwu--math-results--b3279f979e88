module
public import Patience.OrdersSplitDegreeRefinement

/-! # One actual exhaustive factor row, cleanup, and u successor -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitDegreeMachine

open SquareWitnessSelector (advanceLeft nextWord)
open SplitFactorRowMachine (sourceRow)

def rowBound (a d : ℕ) : ℕ := 8*a+4+3^(a-d)*SplitFactorRowMachine.sitePrice a (a-d)

def sitePrice (a d : ℕ) : ℕ := rowBound a d+(a-d)+4*d+6

def tested (w u : List K) (n : ℕ) (acc b last : Bool) : Config :=
  {testReady w u acc with row := SplitFactorRowMachine.finish w u (List.replicate n 0) b last}

def afterTest (w u : List K) (acc b last : Bool) : Config :=
  { testReady w u acc with
    phase := .advance
    row := {SplitFactorRowMachine.finish w u [] b last with out := []} }

def finish (w u : List K) (acc b last : Bool) : Config :=
  {afterTest w u acc b last with phase := .done, iter := .ready true, out := [acc]}

theorem test_row {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d) (acc : Bool) :
    ∃ n ≤ rowBound a d, ∃ last,
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u) acc) =
      tested (TernaryIterator.encode w) (TernaryIterator.encode u)
        (a-d) acc (sourceRow w u).1 last := by
  obtain ⟨n,hn,b,en⟩ := SplitFactorRowMachine.row_input hd w u
  obtain ⟨k,hk,ek⟩ := test_until_done n
    (testReady (TernaryIterator.encode w) (TernaryIterator.encode u) acc) _ rfl en
  exact ⟨k,hk.trans hn,b,ek⟩

theorem account_and_clean {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d) (acc : Bool) :
    ∃ n ≤ rowBound a d+(a-d)+2, ∃ last,
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u) acc) =
      afterTest (TernaryIterator.encode w) (TernaryIterator.encode u)
        (acc && (sourceRow w u).1) (sourceRow w u).1 last := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  obtain ⟨n,hn,last,en⟩ := test_row hd w u acc
  let b := (sourceRow w u).1
  let s := tested ws us (a-d) acc b last
  let c := afterTest ws us (acc && b) b last
  have es : step s={setResidual c (List.replicate (a-d) 0) with phase := .clear} := rfl
  have hc := clear_residual (List.replicate (a-d) 0) c
  rw [List.length_replicate] at hc
  refine ⟨n+1+(a-d+1),by omega,last,?_⟩
  rw [run_add (n+1) (a-d+1),run_add n 1,en]
  change run (a-d+1) (step s)=_
  rw [es,hc]
  rfl

theorem next_row {a d : ℕ} (hd : d≤a) (w : Word a) (u z : Word d)
    (acc : Bool) (hn : nextWord u z) :
    ∃ n≤sitePrice a d,
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u) acc) =
      testReady (TernaryIterator.encode w) (TernaryIterator.encode z) (acc && (sourceRow w u).1) := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  let zs := TernaryIterator.encode z
  let b := (sourceRow w u).1
  obtain ⟨n,hn',last,en⟩ := account_and_clean hd w u acc
  let c := afterTest ws us (acc && b) b last
  have hp : advanceLeft (iterView c)=4*d+2 := by
    change 4*us.length+2*0+2=_
    rw [show us.length=d from TernaryIterator.encode_length u]
  have he : run (4*d+2) c=iterWrite c ⟨.ready false,zs,[]⟩ :=
    advance_run (4*d+2) c _ rfl hp hn
  refine ⟨n+(4*d+2)+1,by unfold sitePrice; omega,?_⟩
  rw [run_add (n+(4*d+2)) 1,run_add n (4*d+2),en]
  change run 1 (run (4*d+2) c)=_
  rw [he]
  rfl

theorem final_row {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (acc : Bool) (hl : TernaryIterator.encode u=List.replicate d 2) :
    ∃ n≤sitePrice a d, ∃ last,
      run n (testReady (TernaryIterator.encode w) (TernaryIterator.encode u) acc) =
      finish (TernaryIterator.encode w) (List.replicate d 0)
        (acc && (sourceRow w u).1) (sourceRow w u).1 last := by
  let ws := TernaryIterator.encode w
  let us := TernaryIterator.encode u
  let b := (sourceRow w u).1
  obtain ⟨n,hn,last,en⟩ := account_and_clean hd w u acc
  let c := afterTest ws us (acc && b) b last
  have hp : advanceLeft (iterView c)=4*d+2 := by
    change 4*us.length+2*0+2=_
    rw [show us.length=d from TernaryIterator.encode_length u]
  have ht : TernaryIterator.run (4*d+2) (iterView c)=⟨.ready true,List.replicate d 0,[]⟩ := by
    change TernaryIterator.run (4*d+2) (TernaryIterator.start (TernaryIterator.encode u))=_
    rw [hl,TernaryIterator.terminal_run]
  have he := advance_run (4*d+2) c _ rfl hp ht
  refine ⟨n+(4*d+2)+2,by unfold sitePrice; omega,last,?_⟩
  rw [run_add (n+(4*d+2)) 2,run_add n (4*d+2),en]
  change run 2 (run (4*d+2) c)=_
  rw [he]
  rfl

end Patience.Orders.FieldSearch.SplitDegreeMachine
