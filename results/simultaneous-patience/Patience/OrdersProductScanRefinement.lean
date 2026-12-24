module
public import Patience.OrdersProductScanMachine

/-! # Exact all-site refinement and physical quadratic bound -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductScanMachine

open Patience.Orders

def placeTarget (c : Config) (xs : List K) : Config :=
  {c with gate := {c.gate with lookup := {c.gate.lookup with word := xs}}}

private theorem target_place_place (c : Config) (xs ys : List K) :
    placeTarget (placeTarget c xs) ys=placeTarget c ys := by
  cases c with
  | mk p i r s g a o => cases g with | mk gp u v ix cv l out => cases l; rfl

private theorem target_self (c : Config) : placeTarget c c.gate.lookup.word=c := by
  cases c with
  | mk p i r s g a o => cases g with | mk gp u v ix cv l out => cases l; rfl

theorem count_target (xs : List K) (c : Config) :
    run (3*xs.length+2) {placeTarget c xs with phase := .init} =
      {placeTarget c [] with
        phase := .restore
        scratch := xs.reverse++c.scratch
        remaining := List.replicate (xs.length+1) ()++c.remaining} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+2=3+(3*xs.length+2) by omega,run_add]
    let c' := {c with scratch := x::c.scratch, remaining := ()::c.remaining}
    change run (3*xs.length+2) {placeTarget c' xs with phase := .init}=_
    rw [ih]
    have h : List.replicate (xs.length+1) () ++ ()::c.remaining =
        List.replicate (xs.length+1+1) ()++c.remaining := by
      conv_rhs => rw [List.replicate_add]
      simp only [List.replicate_one,List.append_assoc,List.singleton_append]
    simp only [c',placeTarget,List.reverse_cons,List.append_assoc,List.singleton_append,h]

theorem restore_target (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .restore, scratch := xs} =
      {placeTarget c (xs.reverse++c.gate.lookup.word) with phase := .next, scratch := []} := by
  induction xs generalizing c with
  | nil => simp [run,step,target_self,List.nil_append]
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {placeTarget c (x::c.gate.lookup.word) with phase := .restore,scratch := xs}=_
    rw [ih,target_place_place]
    simp [List.reverse_cons,List.append_assoc,placeTarget]

theorem initialize_run (w u v : List K) :
    run (5*w.length+3) (start w u v)=ready w u v 0 (w.length+1) true := by
  let c := start [] u v
  have e₁ := count_target w c
  let c' := {placeTarget c [] with remaining := List.replicate (w.length+1) ()}
  have e₂ := restore_target w.reverse c'
  rw [List.length_reverse,List.reverse_reverse] at e₂
  change run (5*w.length+3) {placeTarget c w with phase := .init}=_
  rw [show 5*w.length+3=(3*w.length+2)+(2*w.length+1) by omega,run_add,e₁]
  have hs : c.scratch=[] := rfl
  have hr : c.remaining=[] := rfl
  simp only [hs,hr,List.append_nil]
  change run (2*w.length+1) {c' with phase := .restore,scratch := w.reverse}=_
  rw [e₂]
  have hw : c'.gate.lookup.word=[] := rfl
  rw [hw,List.append_nil]
  rfl

private theorem copy_stutter {A : Type} (c : StackFanoutMachine.Config A) (h : c.pc=.done)
    (n : ℕ) : StackFanoutMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [StackFanoutMachine.run,StackFanoutMachine.step,h,ih]

theorem prepare_copy (n : ℕ) (c : Config) (z : StackFanoutMachine.Config Unit)
    (hp : c.phase=.copyIndex) (h : StackFanoutMachine.run n c.index=z) (ht : z.pc=.done) :
    ∃ k≤n+1, run k c={c with index := z, phase := .gate} := by
  induction n generalizing c with
  | zero =>
    change c.index=z at h
    have hx : c.index.pc=.done := by rw [h]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,hx,←h]
  | succ n ih =>
    by_cases q : c.index.pc=.done
    · rw [copy_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with index := StackFanoutMachine.step c.index} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with index := StackFanoutMachine.step c.index} by simp [step,hp,q]]
      exact hj'

private theorem gate_stutter (g : ProductGateMachine.Config) (h : g.phase=.done)
    (n : ℕ) : ProductGateMachine.run n g=g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ProductGateMachine.run,ProductGateMachine.step,h,ih]

private theorem gate_self (c : Config) (h : c.gate.index.source=[]) :
    gateWrite c (gateView c)=c := by
  cases c with
  | mk p i r s g a o =>
    cases g with
    | mk gp u v gi cv l go => cases i; cases gi; simp_all [gateWrite,gateView]

private theorem gate_write_write (c : Config) (x y : ProductGateMachine.Config) :
    gateWrite (gateWrite c x) y=gateWrite c y := by
  cases c with | mk p i r s g a o => cases i; rfl

theorem gate_until_done (n : ℕ) (c : Config) (z : ProductGateMachine.Config)
    (hp : c.phase=.gate) (hb : c.gate.index.source=[])
    (h : ProductGateMachine.run n (gateView c)=z) :
    ∃ k≤n, run k c=gateWrite c z := by
  induction n generalizing c with
  | zero =>
    change gateView c=z at h
    exact ⟨0,by omega,by rw [←h,gate_self c hb]; rfl⟩
  | succ n ih =>
    by_cases q : c.gate.phase=.done
    · have e := gate_stutter (gateView c) q (n+1)
      rw [e] at h
      exact ⟨0,by omega,by rw [←h,gate_self c hb]; rfl⟩
    · let nc := gateWrite c (ProductGateMachine.step (gateView c))
      have he : step c=nc := by simp [step,hp,q,nc]
      have hh : ProductGateMachine.run n (gateView nc)=z := by
        rw [show gateView nc=ProductGateMachine.step (gateView c) from gate_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he,hj']
      simp [nc,gate_write_write]

def paintLeft (c : Config) (xs : List K) : Config :=
  {c with gate := {c.gate with u := {c.gate.u with copyA := xs}}}

def paintRight (c : Config) (xs : List K) : Config :=
  {c with gate := {c.gate with v := {c.gate.v with copyA := xs}}}

theorem drain_left (xs : List K) (c : Config) :
    run (xs.length+1) {paintLeft c xs with phase := .drainLeft} =
      {paintLeft c [] with phase := .drainRight} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {paintLeft c xs with phase := .drainLeft}=_
    exact ih

theorem drain_right (xs : List K) (c : Config) :
    run (xs.length+1) {paintRight c xs with phase := .drainRight} =
      {paintRight c [] with phase := .advance} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run (xs.length+1) {paintRight c xs with phase := .drainRight}=_
    exact ih

end Patience.Orders.FieldSearch.ProductScanMachine
