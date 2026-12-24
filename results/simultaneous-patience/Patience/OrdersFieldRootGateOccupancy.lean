module
public import Patience.OrdersFieldRootGateDrain

/-! # Real RootGate scratch and aliased index potential
The square/multiple ProductGate calls retain their logical sources.
The square's v source is the RootGate y.copyA owner; both child
indices alias the RootGate index source. The combined per-step
bound covers the child scratch and both of these named owners.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldRootGateDrainMachine

open Patience.Orders.FieldSearch
open FieldProductGateDrainMachine (fan lookup)

theorem fan_source_step (c : StackFanoutMachine.Config A) :
    (StackFanoutMachine.step c).source.length ≤ c.source.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [StackFanoutMachine.step,hp]
  all_goals try split
  all_goals simp_all
  omega

theorem gate_v_source_step (c : ProductGateMachine.Config) :
    (ProductGateMachine.step c).v.source.length ≤ c.v.source.length+1 := by
  have h := fan_source_step c.v
  generalize hp : c.phase=p
  cases p <;> simp only [ProductGateMachine.step,hp]
  all_goals try split
  all_goals simp_all [ProductGateMachine.convolutionWrite,ProductGateMachine.lookupWrite]

theorem lookup_index_step (c : TernaryLookupMachine.Config) :
    (TernaryLookupMachine.step c).index.length ≤ c.index.length := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryLookupMachine.step,hp]
  all_goals try split
  all_goals simp_all

theorem gate_index_source_step (c : ProductGateMachine.Config) :
    (ProductGateMachine.step c).index.source.length ≤ c.index.source.length+1 := by
  have h := fan_source_step c.index
  have hl := lookup_index_step (ProductGateMachine.lookupView c)
  generalize hp : c.phase=p
  cases p <;> simp only [ProductGateMachine.step,hp]
  all_goals try split
  all_goals simp_all [ProductGateMachine.convolutionWrite,ProductGateMachine.lookupWrite,
    ProductGateMachine.lookupView]
  omega

def withIndex (c : RootGateMachine.Config) : ℕ := occupancy c+c.index.length

theorem square_alias_bound (c : RootGateMachine.Config) :
    withIndex (RootGateMachine.convWrite true c (ProductGateMachine.step (RootGateMachine.convView true c))) ≤
      withIndex c+3 := by
  let g := RootGateMachine.convView true c
  have hg := FieldProductGateDrainMachine.product_gate_occupancy_step g
  have hv := gate_v_source_step g
  have hi := gate_index_source_step g
  simp [g,withIndex,occupancy,FieldRootGateBankMachine.localOccupancy,RootGateMachine.convWrite,
    RootGateMachine.convView,FieldProductGateDrainMachine.occupancy,fan,lookup] at *
  omega

theorem multiple_alias_bound (c : RootGateMachine.Config) :
    withIndex (RootGateMachine.convWrite false c (ProductGateMachine.step (RootGateMachine.convView false c))) ≤
      withIndex c+3 := by
  let g := RootGateMachine.convView false c
  have hg := FieldProductGateDrainMachine.product_gate_occupancy_step g
  have hi := gate_index_source_step g
  simp [g,withIndex,occupancy,FieldRootGateBankMachine.localOccupancy,RootGateMachine.convWrite,
    RootGateMachine.convView,FieldProductGateDrainMachine.occupancy,fan,lookup] at *
  omega

theorem lookup_alias_bound (c : RootGateMachine.Config) :
    withIndex (RootGateMachine.lookupWrite c (TernaryLookupMachine.step (RootGateMachine.lookupView c))) ≤
      withIndex c+3 := by
  have h := FieldProductGateDrainMachine.lookup_step (RootGateMachine.lookupView c)
  have hi := lookup_index_step (RootGateMachine.lookupView c)
  simp only [withIndex,occupancy,FieldRootGateBankMachine.localOccupancy,RootGateMachine.lookupWrite,
    RootGateMachine.lookupView,lookup] at *
  omega

set_option maxHeartbeats 1000000 in
theorem root_with_index_step (c : RootGateMachine.Config) :
    withIndex (RootGateMachine.step c) ≤ withIndex c+3 := by
  have hY := FieldProductGateDrainMachine.fan_step c.y
  have hs := square_alias_bound c
  have hm := multiple_alias_bound c
  have hl := lookup_alias_bound c
  generalize hp : c.phase=p
  cases p with
  | convolution side =>
    cases side <;> simp only [RootGateMachine.step,hp]
    all_goals split
    all_goals try exact hs
    all_goals try exact hm
    all_goals simp [withIndex,occupancy,FieldRootGateBankMachine.localOccupancy]
  | _ =>
    simp only [RootGateMachine.step,hp]
    try split
    all_goals try exact hl
    all_goals clear hs hm hl
    all_goals simp_all [withIndex,occupancy,FieldRootGateBankMachine.localOccupancy,fan,lookup,
      FieldProductGateDrainMachine.occupancy]
    first | done | omega

theorem root_with_index_run (n : ℕ) (c : RootGateMachine.Config) :
    withIndex (RootGateMachine.run n c) ≤ withIndex c+3*n := by
  induction n generalizing c with
  | zero => simp only [RootGateMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [RootGateMachine.run]
    have h := ih (RootGateMachine.step c)
    have hs := root_with_index_step c
    omega

theorem root_start_potential (m x y v : List K) (i : List Unit) :
    withIndex (RootGateMachine.start m x y v i)=i.length := by
  simp [withIndex,occupancy,FieldRootGateBankMachine.localOccupancy,FieldProductGateDrainMachine.occupancy,
    fan,lookup,RootGateMachine.start,StoredConvolutionFrame.callStart,ProductGateMachine.start,
    StackFanoutMachine.start,TernaryConvolutionInput.start,TernaryConvolutionStream.start,TernaryLookupMachine.start]

def placeholders (c : RootGateMachine.Config) : Prop :=
  c.square.u.source=[] ∧ c.square.v.source=[] ∧ c.square.index.source=[] ∧
    c.multiple.index.source=[] ∧ c.lookup.index=[]

theorem root_start_placeholders (m x y v : List K) (i : List Unit) :
    placeholders (RootGateMachine.start m x y v i) := by repeat' constructor

theorem root_step_placeholders (c : RootGateMachine.Config) (h : placeholders c) :
    placeholders (RootGateMachine.step c) := by
  generalize hp : c.phase=p
  cases p with
  | convolution side =>
    cases side <;> simp only [RootGateMachine.step,hp]
    all_goals split
    all_goals simp_all [placeholders,RootGateMachine.convWrite]
  | _ =>
    simp only [RootGateMachine.step,hp]
    try split
    all_goals simp_all [placeholders,RootGateMachine.lookupWrite]

theorem root_run_placeholders (n : ℕ) (c : RootGateMachine.Config) (h : placeholders c) :
    placeholders (RootGateMachine.run n c) := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih (RootGateMachine.step c) (root_step_placeholders c h)

private theorem staged_cost (a b l : ℕ) : (a+18)+(b+18)+(l+7)=(a+b+l)+43 := by omega

theorem root_cleanup_budget (n : ℕ) (m x y v : List K) (i : List Unit) :
    let c := RootGateMachine.run n (RootGateMachine.start m x y v i)
    (FieldProductGateDrainMachine.occupancy c.square+18)+
      (FieldProductGateDrainMachine.occupancy (childCleaned true c).multiple+18)+
      (FieldRootGateBankMachine.localOccupancy (childrenCleaned c)+7) ≤ i.length+3*n+43 := by
  let c := RootGateMachine.run n (RootGateMachine.start m x y v i)
  have h := root_with_index_run n (RootGateMachine.start m x y v i)
  rw [root_start_potential] at h
  change (FieldProductGateDrainMachine.occupancy c.square+18)+
      (FieldProductGateDrainMachine.occupancy (childCleaned true c).multiple+18)+
      (FieldRootGateBankMachine.localOccupancy (childrenCleaned c)+7) ≤ i.length+3*n+43
  unfold childrenCleaned
  rw [multiple_unchanged_after_square,local_occupancy_childCleaned,local_occupancy_childCleaned,staged_cost]
  have hb : occupancy c ≤ i.length+3*n :=
    Nat.le_trans (Nat.le_add_right (occupancy c) c.index.length) h
  exact Nat.add_le_add_right hb 43

end Patience.Orders.Query.FieldRootGateDrainMachine
