module
public import Patience.OrdersProductGateMachine

/-! # Exact reusable storage frame after one product coefficient

Only the two unused factor-copy suffixes and the result bit can be live
outside preserved originals after a valid site. The time bound is unchanged. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductGateFrame

open Patience.Orders
open TernaryConvolutionInput in
def storeAccumulator (c : Config) (q : TernaryConvolutionMachine.Config) : Config :=
  { c with
    acc := q.pc
    left := { c.left with forward := q.xs }
    right := { c.right with backward := q.ys }
    output := q.output }

open TernaryConvolutionInput in
theorem accumulator_storage (n : ℕ) (c : Config) (h : c.stage=.accumulate) :
    run n c=storeAccumulator c (TernaryConvolutionMachine.run n (accView c)) := by
  induction n generalizing c with
  | zero =>
    cases c with
    | mk p l r ac o => cases l; cases r; rfl
  | succ n ih =>
    have hs : (step c).stage=.accumulate := by simp [step,h]
    change run n (step c) = storeAccumulator c (TernaryConvolutionMachine.run n
      (TernaryConvolutionMachine.step (accView c)))
    rw [ih _ hs]
    have hv : accView (step c)=TernaryConvolutionMachine.step (accView c) := by
      simp [step,accView,h]
    rw [hv]
    simp [step,h,storeAccumulator]

open TernaryConvolutionInput in
def convolutionEnd (xs ys : List K) (n : ℕ) (z : K) : Config :=
  ⟨.accumulate,⟨.done,xs.drop n,[],[],[]⟩,⟨.done,ys.drop n,[],[],[]⟩,.done,[z]⟩

open TernaryConvolutionInput in
theorem convolution_exact {a b : ℕ} (u : Word a) (v : Word b) (t : ℕ) :
    ∃ k≤10*(t+1)+7,
      run k (start true true (TernaryIterator.encode u) (TernaryIterator.encode v)
        (List.replicate (t+1) ()) (List.replicate (t+1) ())) =
      convolutionEnd (TernaryIterator.encode u) (TernaryIterator.encode v) (t+1)
        (Gates.coeffRun (monicCoeff u) (monicCoeff v) t (t+1)).1 := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let n := t+1
  let c := start true true xs ys (List.replicate n ()) (List.replicate n ())
  let lx : TernaryConvolutionStream.Config := ⟨.done,xs.drop n,[],[],TernaryConvolutionStream.selected true xs n⟩
  let ry : TernaryConvolutionStream.Config := ⟨.done,ys.drop n,[],(TernaryConvolutionStream.selected true ys n).reverse,[]⟩
  obtain ⟨j,hj,ej⟩ := buildLeft (5*n+2) c lx rfl (TernaryConvolutionStream.forward_run true xs n) rfl
  let cl := {c with left := lx, stage := .buildRight}
  obtain ⟨k,hk,ek⟩ := buildRight (3*n+1) cl ry rfl (TernaryConvolutionStream.backward_run true ys n) rfl
  refine ⟨j+k+(2*n+2),by dsimp [n] at *; omega,?_⟩
  change run (j+k+(2*n+2)) c=_
  rw [run_add (j+k) (2*n+2),run_add j k,ej]
  change run (2*n+2) (run k cl)=_
  rw [ek]
  let cr := {cl with right := ry, stage := .accumulate}
  change run (2*n+2) cr=_
  rw [accumulator_storage (2*n+2) cr (by rfl)]
  have h : TernaryConvolutionMachine.run (2*n+2) (accView cr) =
      ⟨.done,[],[],[(Gates.coeffRun (monicCoeff u) (monicCoeff v) t (t+1)).1]⟩ := by
    change TernaryConvolutionMachine.run (2*n+2) (TernaryConvolutionMachine.start
      (TernaryConvolutionStream.selected true xs n) (TernaryConvolutionStream.selected true ys n).reverse)=_
    dsimp only [xs,ys,n]
    rw [TernaryConvolutionStream.selected_word,reverse_selected]
    simp only [TernaryConvolutionStream.coefficient_word,ite_true]
    exact TernaryConvolutionMachine.coefficient_stream (monicCoeff u) (monicCoeff v) t
  rw [h]
  rfl

open ProductGateMachine in
def siteEnd (ws xs ys : List K) (n : ℕ) (bit : Bool) : Config :=
  ⟨.done,⟨.done,false,xs,[],xs.drop n,[]⟩,⟨.done,false,ys,[],ys.drop n,[]⟩,
    ⟨.done,true,[],[],[],[]⟩,⟨.accumulate,⟨.done,[],[],[],[]⟩,⟨.done,[],[],[],[]⟩,.done,[]⟩,
    ⟨.done,ws,[],[],[]⟩,[bit]⟩

open ProductGateMachine in
theorem site_exact {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (t : Fin (a+1)) :
    ∃ k≤9*a+17*t.val+37,
      run k (start (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) (List.replicate t.val ())) =
      siteEnd (TernaryIterator.encode w) (TernaryIterator.encode u) (TernaryIterator.encode v)
        (t.val+1) (Gates.prodGate w u v t).1 := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let ws := TernaryIterator.encode w
  let I := List.replicate t.val ()
  let c := start ws xs ys I
  let lx : StackFanoutMachine.Config K := ⟨.done,false,xs,[],xs,[]⟩
  let ry : StackFanoutMachine.Config K := ⟨.done,false,ys,[],ys,[]⟩
  let ci : StackFanoutMachine.Config Unit := ⟨.done,true,I,[],I,I⟩
  let c1 := {c with phase := .copyRight, u := lx}
  let c2 := {c1 with phase := .copyIndex, v := ry}
  let c3 := {c2 with phase := .addLeft, index := ci}
  let c4 := {c3 with phase := .convolve, index := {ci with copyA := ()::I, copyB := ()::I}}
  obtain ⟨j,hj,ej⟩ := prepare_left (5*xs.length+2) c lx rfl (StackFanoutMachine.fanout_single xs) rfl
  obtain ⟨k,hk,ek⟩ := prepare_right (5*ys.length+2) c1 ry rfl (StackFanoutMachine.fanout_single ys) rfl
  obtain ⟨l,hl,el⟩ := prepare_index (6*I.length+2) c2 ci rfl (StackFanoutMachine.fanout_double I) rfl
  have e4 : run 2 c3=c4 := rfl
  let x := (Gates.coeffRun (monicCoeff u) (monicCoeff v) t (t+1)).1
  obtain ⟨r,hr,er⟩ := convolution_exact u v t
  let dst := convolutionEnd xs ys (t.val+1) x
  obtain ⟨p,hp,ep⟩ := prepare_convolution r c4 dst rfl (by exact ⟨rfl,rfl,rfl,rfl⟩) er rfl rfl
  let c5 := {convolutionWrite c4 dst with phase := .lookup}
  let yc : TernaryLookupMachine.Config := ⟨.done,ws,[],[],[monicCoeff w t]⟩
  have ey : TernaryLookupMachine.run (TernaryLookupMachine.lookupPrice a t) (lookupView c5)=yc :=
    TernaryLookupMachine.monic_lookup w t
  obtain ⟨q,hq,eq⟩ := prepare_lookup (TernaryLookupMachine.lookupPrice a t) c5 yc rfl rfl ey rfl
  let c6 := {lookupWrite c5 yc with phase := .loadProduct}
  have emit : run 3 c6=siteEnd ws xs ys (t.val+1) (Gates.prodGate w u v t).1 := rfl
  refine ⟨j+k+l+2+p+q+3,?_ ,?_⟩
  · have hxs : xs.length=d := TernaryIterator.encode_length u
    have hys : ys.length=a-d := TernaryIterator.encode_length v
    have hI : I.length=t.val := List.length_replicate
    have hlook := TernaryLookupMachine.lookupPrice_le a t.val
    omega
  · change run (j+k+l+2+p+q+3) c=_
    rw [run_add (j+k+l+2+p+q) 3,run_add (j+k+l+2+p) q,run_add (j+k+l+2) p,
      run_add (j+k+l) 2,run_add (j+k) l,run_add j k,ej]
    change run 3 (run q (run p (run 2 (run l (run k c1)))))=_
    rw [ek]
    change run 3 (run q (run p (run 2 (run l c2))))=_
    rw [el]
    change run 3 (run q (run p (run 2 c3)))=_
    rw [e4,ep]
    change run 3 (run q c5)=_
    rw [eq]
    exact emit

end Patience.Orders.FieldSearch.ProductGateFrame
