module
public import Patience.OrdersRootScanMachine

/-! # Transition refinements for initialization, copying, and cleanup -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootScanMachine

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
    run (4*xs.length+2) {placeTarget c xs with phase := .init} =
      {placeTarget c [] with
        phase := .restore
        scratch := xs.reverse++c.scratch
        remaining := List.replicate (2*xs.length+1) ()++c.remaining} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 4*(xs.length+1)+2=4+(4*xs.length+2) by omega,run_add]
    let c' := {c with scratch := x::c.scratch, remaining := ()::()::c.remaining}
    change run (4*xs.length+2) {placeTarget c' xs with phase := .init}=_
    rw [ih]
    have h : List.replicate (2*xs.length+1) () ++ ()::()::c.remaining =
        List.replicate (2*(xs.length+1)+1) ()++c.remaining := by
      rw [show 2*(xs.length+1)+1=(2*xs.length+1)+2 by omega]
      conv_rhs => rw [List.replicate_add]
      simp only [List.append_assoc]
      rfl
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

theorem initialize_run (m w y v : List K) :
    run (6*w.length+3) (start m w y v)=ready m w y v 0 (2*w.length+1) true := by
  let c := start m [] y v
  have e₁ := count_target w c
  let c' := {placeTarget c [] with remaining := List.replicate (2*w.length+1) ()}
  have e₂ := restore_target w.reverse c'
  rw [List.length_reverse,List.reverse_reverse] at e₂
  change run (6*w.length+3) {placeTarget c w with phase := .init}=_
  rw [show 6*w.length+3=(4*w.length+2)+(2*w.length+1) by omega,run_add,e₁]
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

private theorem gate_stutter (g : RootGateMachine.Config) (h : g.phase=.done)
    (n : ℕ) : RootGateMachine.run n g=g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [RootGateMachine.run,RootGateMachine.step,h,ih]

private theorem gate_self (c : Config) (h : c.gate.index=[]) :
    gateWrite c (gateView c)=c := by
  cases c with
  | mk p i r s g a o =>
    cases g; cases i; simp_all [gateWrite,gateView]

private theorem gate_write_write (c : Config) (x y : RootGateMachine.Config) :
    gateWrite (gateWrite c x) y=gateWrite c y := by
  cases c with | mk p i r s g a o => cases i; rfl

theorem gate_until_done (n : ℕ) (c : Config) (z : RootGateMachine.Config)
    (hp : c.phase=.gate) (hb : c.gate.index=[])
    (h : RootGateMachine.run n (gateView c)=z) :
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
    · let nc := gateWrite c (RootGateMachine.step (gateView c))
      have he : step c=nc := by simp [step,hp,q,nc]
      have hh : RootGateMachine.run n (gateView nc)=z := by
        rw [show gateView nc=RootGateMachine.step (gateView c) from gate_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih nc hp rfl hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he,hj']
      simp [nc,gate_write_write]


theorem drain_residual (bank : Residual) (xs : List K) (c : Config) :
    run (xs.length+1) {c with gate := setResidual bank c.gate xs, phase := .drain bank} =
      {c with gate := setResidual bank c.gate [], phase := afterDrain bank} := by
  induction xs with
  | nil => simp [run,step,residual_set]
  | cons x xs ih =>
    rw [List.length_cons,show xs.length+1+1=1+(xs.length+1) by omega,run_add]
    have e : run 1 {c with gate := setResidual bank c.gate (x::xs), phase := .drain bank} =
        {c with gate := setResidual bank c.gate xs, phase := .drain bank} := by
      simp [run,step,residual_set,residual_set_set]
    rw [e]
    exact ih

theorem residual_self (r : Residual) (g : RootGateMachine.Config) :
    setResidual r g (residual r g)=g := by
  cases g with
  | mk p y i sq m l o =>
    cases y
    cases sq with
    | mk p u v idx cv lk out =>
      cases u
      cases v
      cases m with
      | mk mp mu mv mi mc ml mo => cases mu; cases mv; cases r <;> rfl

theorem drain_current (bank : Residual) (c : Config) (hp : c.phase=.drain bank) :
    run ((residual bank c.gate).length+1) c =
      {c with gate := setResidual bank c.gate [], phase := afterDrain bank} := by
  have h := drain_residual bank (residual bank c.gate) c
  rw [residual_self] at h
  cases c
  simp_all

end Patience.Orders.FieldSearch.RootScanMachine
