module
public import Patience.OrdersRootGateRefinement

/-! # Physical result and exact residual bank contents of rootGate -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootGateMachine

open Patience.Orders
open StoredConvolutionFrame

/-- Specification of live residual banks. This is not a transition:
the controller reaches it by physical copy, lookup and arithmetic steps. -/
def finish (m x y v : List K) (index : List Unit) (b : Bool) : Config :=
  let c := start m x y v index
  let cy := {c with y := ⟨.done,false,y,[],y,[]⟩}
  let bs := convWrite true cy (callEnd [] y y index 0)
  let bm := convWrite false bs (callEnd [] m v index 0)
  let cl := lookupWrite bm ⟨.done,x,[],[],[]⟩
  { cl with
    phase := .done
    square := {cl.square with conv := {cl.square.conv with output := []}}
    multiple := {cl.multiple with conv := {cl.multiple.conv with output := []}}
    out := [b] }

/-- The two exact source convolutions, lower lookup and actual rail
comparison, including physical copies, take at most 29a+33i+72 local
stack moves. The single supplied unary index is consumed, and m,x,y,v
are retained. Unused copies remain in the terminal residual banks. -/
theorem rootGate_input {a : ℕ} (m x y v : Word a) (i : Fin (2*a+1)) :
    ∃ k≤29*a+33*i.val+72,
      run k (start (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) (List.replicate i.val ())) =
      finish (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) (List.replicate i.val ())
        (Gates.rootGate m x y v i).1 := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let vw := TernaryIterator.encode v
  let I := List.replicate i.val ()
  let c := start mw xw yw vw I
  let yc : StackFanoutMachine.Config K := ⟨.done,false,yw,[],yw,[]⟩
  let c1 := {c with y := yc, phase := .convolution true}
  obtain ⟨j,hj,ej⟩ := prepare_y (5*yw.length+2) c yc rfl (StackFanoutMachine.fanout_single yw) rfl
  let b := (Gates.coeffRun (lower y) (lower y) i (i+1)).1
  let d := (Gates.coeffRun (monicCoeff m) (lower v) i (i+1)).1
  let g1 := callEnd [] yw yw I b
  let c2 := {convWrite true c1 g1 with phase := .convolution false}
  obtain ⟨p,hp,ep⟩ := call_exact y y false false [] i
  have E1 : run (p+1) c1=c2 :=
    convolution_run p true c1 g1 rfl (by exact ⟨rfl,rfl,rfl⟩) ep (by exact ⟨rfl,rfl,rfl,rfl⟩)
  let g2 := callEnd [] mw vw I d
  let c3 := {convWrite false c2 g2 with phase := .lookup}
  obtain ⟨q,hq,eq⟩ := call_exact m v true false [] i
  have E2 : run (q+1) c2=c3 :=
    convolution_run q false c2 g2 rfl rfl eq (by exact ⟨rfl,rfl,rfl,rfl⟩)
  let xl : TernaryLookupMachine.Config := ⟨.done,xw,[],[],[lower x i]⟩
  let c4 := {lookupWrite c3 xl with phase := .loadSquare}
  have ex : TernaryLookupMachine.run (TernaryLookupMachine.lookupPrice a i) (lookupView c3)=xl :=
    TernaryLookupMachine.lower_lookup x i
  obtain ⟨r,hr,er⟩ := prepare_lookup (TernaryLookupMachine.lookupPrice a i) c3 xl rfl rfl ex rfl
  have E4 : run 4 c4=finish mw xw yw vw I (Gates.rootGate m x y v i).1 := rfl
  refine ⟨j+(p+1)+(q+1)+r+4,?_ ,?_⟩
  · have hy : yw.length=a := TernaryIterator.encode_length y
    have hlook := TernaryLookupMachine.lookupPrice_le a i.val
    omega
  · change run (j+(p+1)+(q+1)+r+4) c=_
    rw [run_add (j+(p+1)+(q+1)+r) 4,run_add (j+(p+1)+(q+1)) r,
      run_add (j+(p+1)) (q+1),run_add j (p+1),ej]
    change run 4 (run r (run (q+1) (run (p+1) c1)))=_
    rw [E1,E2,er]
    exact E4

end Patience.Orders.FieldSearch.RootGateMachine
