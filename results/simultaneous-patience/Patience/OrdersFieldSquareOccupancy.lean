module
public import Patience.OrdersFieldSquareBudget

/-! # Actual square selector stack potential, including the shared y/v words -/
@[expose] public section
namespace Patience.Orders.Query.FieldSquareDrainMachine

open Patience.Orders.FieldSearch

theorem iterator_stack_step (c : TernaryIterator.Config) :
    (TernaryIterator.step c).word.length+(TernaryIterator.step c).work.length ≤
      c.word.length+c.work.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryIterator.step,hp]
  all_goals try split
  all_goals simp_all
  all_goals omega

theorem product_u_source_step (c : ProductGateMachine.Config) :
    (ProductGateMachine.step c).u.source.length ≤ c.u.source.length+1 := by
  have h := FieldRootGateDrainMachine.fan_source_step c.u
  generalize hp : c.phase=p
  cases p <;> simp only [ProductGateMachine.step,hp]
  all_goals try split
  all_goals simp_all [ProductGateMachine.convolutionWrite,ProductGateMachine.lookupWrite]

theorem root_y_word_step (c : RootGateMachine.Config) :
    (RootGateMachine.step c).y.source.length ≤ c.y.source.length+1 := by
  have hy := FieldRootGateDrainMachine.fan_source_step c.y
  have hu := product_u_source_step (RootGateMachine.convView true c)
  generalize hp : c.phase=p
  cases p with
  | convolution side =>
    cases side <;> simp only [RootGateMachine.step,hp]
    all_goals split
    all_goals simp_all [RootGateMachine.convView,RootGateMachine.convWrite]
  | _ =>
    simp only [RootGateMachine.step,hp]
    try split
    all_goals simp_all [RootGateMachine.lookupWrite]

theorem root_v_word_step (c : RootGateMachine.Config) :
    (RootGateMachine.step c).multiple.v.source.length ≤ c.multiple.v.source.length+1 := by
  have hv := FieldRootGateDrainMachine.gate_v_source_step (RootGateMachine.convView false c)
  generalize hp : c.phase=p
  cases p with
  | convolution side =>
    cases side <;> simp only [RootGateMachine.step,hp]
    all_goals split
    all_goals simp_all [RootGateMachine.convView,RootGateMachine.convWrite]
  | _ =>
    simp only [RootGateMachine.step,hp]
    try split
    all_goals simp_all [RootGateMachine.lookupWrite]

theorem scan_y_word_step (c : RootScanMachine.Config) :
    (RootScanMachine.step c).gate.y.source.length ≤ c.gate.y.source.length+1 := by
  have h := root_y_word_step (RootScanMachine.gateView c)
  generalize hp : c.phase=p
  cases p with
  | drain r =>
    cases r <;> simp only [RootScanMachine.step,hp,RootScanMachine.residual]
    all_goals split
    all_goals simp_all [RootScanMachine.setResidual]
  | _ =>
    simp only [RootScanMachine.step,hp]
    try split
    try split
    all_goals simp_all [RootScanMachine.gateView,RootScanMachine.gateWrite,RootScanMachine.restart]

theorem scan_v_word_step (c : RootScanMachine.Config) :
    (RootScanMachine.step c).gate.multiple.v.source.length ≤ c.gate.multiple.v.source.length+1 := by
  have h := root_v_word_step (RootScanMachine.gateView c)
  generalize hp : c.phase=p
  cases p with
  | drain r =>
    cases r <;> simp only [RootScanMachine.step,hp,RootScanMachine.residual]
    all_goals split
    all_goals simp_all [RootScanMachine.setResidual]
  | _ =>
    simp only [RootScanMachine.step,hp]
    try split
    try split
    all_goals simp_all [RootScanMachine.gateView,RootScanMachine.gateWrite,RootScanMachine.restart,
      ProductScanMachine.restart]

def innerOccupancy (c : SquareWitnessSelector.Config) : ℕ :=
  FieldRootScanDrainMachine.occupancy c.scan+(SquareWitnessSelector.candidate c).length+
    c.scratch.length+c.out.length

theorem set_candidate_scan_occupancy (c : SquareWitnessSelector.Config) (xs : List K) :
    FieldRootScanDrainMachine.occupancy (SquareWitnessSelector.setCandidate c xs).scan=
      FieldRootScanDrainMachine.occupancy c.scan := by
  simp only [SquareWitnessSelector.setCandidate,FieldRootScanDrainMachine.occupancy,
    FieldRootScanBankMachine.localOccupancy,FieldRootGateDrainMachine.occupancy,
    FieldRootGateBankMachine.localOccupancy,FieldProductGateDrainMachine.occupancy,
    FieldProductGateDrainMachine.fan,FieldProductGateDrainMachine.lookup]

theorem set_y_scan_occupancy (c : SquareWitnessSelector.Config) (xs : List K) :
    FieldRootScanDrainMachine.occupancy (SquareWitnessSelector.setY c xs).scan=
      FieldRootScanDrainMachine.occupancy c.scan := by
  simp only [SquareWitnessSelector.setY,FieldRootScanDrainMachine.occupancy,
    FieldRootScanBankMachine.localOccupancy,FieldRootGateDrainMachine.occupancy,
    FieldRootGateBankMachine.localOccupancy]

theorem inner_restart_scan (c : RootScanMachine.Config) :
    FieldRootScanDrainMachine.occupancy (SquareWitnessSelector.restart c)=
      FieldRootScanDrainMachine.occupancy c := rfl

theorem inner_out_update (c : RootScanMachine.Config) (out : List Bool) :
    FieldRootScanDrainMachine.occupancy {c with out := out}+c.out.length =
      FieldRootScanDrainMachine.occupancy c+out.length := by
  simp only [FieldRootScanDrainMachine.occupancy,FieldRootScanBankMachine.localOccupancy]
  omega

theorem inner_index_update (c : RootScanMachine.Config) (src : List Unit) :
    FieldRootScanDrainMachine.occupancy {c with index := {c.index with source := src}}+
        c.index.source.length =
      FieldRootScanDrainMachine.occupancy c+src.length := by
  simp only [FieldRootScanDrainMachine.occupancy,FieldRootScanBankMachine.localOccupancy]
  omega

theorem inner_iter_write (c : SquareWitnessSelector.Config) (t : TernaryIterator.Config) :
    innerOccupancy (SquareWitnessSelector.iterWrite c t)=
      FieldRootScanDrainMachine.occupancy c.scan+t.word.length+t.work.length+c.out.length := by
  change FieldRootScanDrainMachine.occupancy (SquareWitnessSelector.setCandidate c t.word).scan+
    t.word.length+t.work.length+c.out.length=_
  rw [set_candidate_scan_occupancy]

theorem inner_occupancy_step (c : SquareWitnessSelector.Config) :
    innerOccupancy (SquareWitnessSelector.step c) ≤ innerOccupancy c+4 := by
  have hs := FieldRootScanDrainMachine.scan_occupancy_step c.scan
  have hv := scan_v_word_step c.scan
  have hi := iterator_stack_step (SquareWitnessSelector.iterView c)
  generalize hp : c.phase=p
  cases p <;> simp only [SquareWitnessSelector.step,hp]
  all_goals try split
  all_goals try split
  all_goals try simp only [inner_iter_write]
  all_goals simp only [innerOccupancy,set_candidate_scan_occupancy,set_y_scan_occupancy,inner_restart_scan]
  all_goals simp only [SquareWitnessSelector.iterView,SquareWitnessSelector.candidate] at hi ⊢
  all_goals try simp only [SquareWitnessSelector.setCandidate,
    SquareWitnessSelector.setY,SquareWitnessSelector.restart,List.length_cons]
  all_goals try have h := congrArg List.length (by assumption : c.scratch = _)
  all_goals try simp only [List.length_cons] at *
  all_goals try omega
  case h_2 =>
    rename_i bs he
    have h := inner_out_update c.scan bs
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    omega
  case h_2 =>
    rename_i xs he
    have h := inner_index_update c.scan xs
    dsimp only at h
    have hl := congrArg List.length he
    simp only [List.length_cons] at hl
    omega

theorem inner_y_word_step (c : SquareWitnessSelector.Config) :
    (SquareWitnessSelector.step c).scan.gate.y.source.length ≤ c.scan.gate.y.source.length+1 := by
  have h := scan_y_word_step c.scan
  generalize hp : c.phase=p
  cases p <;> simp only [SquareWitnessSelector.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [SquareWitnessSelector.setY,SquareWitnessSelector.setCandidate,
    SquareWitnessSelector.iterWrite,SquareWitnessSelector.restart]
  omega

theorem occupancy_split (c : SquareOuterMachine.Config) :
    occupancy c=innerOccupancy c.inner+(SquareOuterMachine.candidate c).length+c.scratch.length+c.out.length := by
  unfold occupancy FieldSquareBankMachine.localOccupancy innerOccupancy SquareOuterMachine.candidate
    SquareWitnessSelector.candidate
  omega

theorem outer_phase_occupancy (c : SquareOuterMachine.Config) (p : SquareOuterMachine.Phase) :
    occupancy {c with phase := p}=occupancy c := rfl

theorem inner_phase_occupancy (c : SquareWitnessSelector.Config) (p : SquareWitnessSelector.Phase) :
    innerOccupancy {c with phase := p}=innerOccupancy c := rfl

theorem inner_y_occupancy (c : SquareWitnessSelector.Config) (xs : List K) :
    innerOccupancy (SquareWitnessSelector.setY c xs)=innerOccupancy c := by
  have h := set_y_scan_occupancy c xs
  change FieldRootScanDrainMachine.occupancy (SquareWitnessSelector.setY c xs).scan+
    (SquareWitnessSelector.candidate c).length+c.scratch.length+c.out.length=_
  rw [h]
  rfl

theorem outer_y_write (c : SquareOuterMachine.Config) (ys : List K) :
    occupancy (SquareOuterMachine.setCandidate c ys)=innerOccupancy c.inner+ys.length+c.scratch.length+c.out.length := by
  rw [occupancy_split]
  change innerOccupancy (SquareWitnessSelector.setY c.inner ys)+ys.length+c.scratch.length+c.out.length=_
  rw [inner_y_occupancy]

theorem inner_v_write (c : SquareWitnessSelector.Config) (vs : List K) :
    innerOccupancy (SquareWitnessSelector.setCandidate c vs)=
      FieldRootScanDrainMachine.occupancy c.scan+vs.length+c.scratch.length+c.out.length := by
  have h := set_candidate_scan_occupancy c vs
  change FieldRootScanDrainMachine.occupancy (SquareWitnessSelector.setCandidate c vs).scan+
    vs.length+c.scratch.length+c.out.length=_
  rw [h]

theorem outer_modulus_occupancy (c : SquareOuterMachine.Config) (xs : List K) :
    occupancy (SquareOuterMachine.setModulus c xs)=occupancy c := by
  simp only [occupancy_split,innerOccupancy,SquareOuterMachine.setModulus,SquareOuterMachine.candidate,
    SquareWitnessSelector.candidate,FieldRootScanDrainMachine.occupancy,FieldRootScanBankMachine.localOccupancy,
    FieldRootGateDrainMachine.occupancy,FieldRootGateBankMachine.localOccupancy,
    FieldProductGateDrainMachine.occupancy,FieldProductGateDrainMachine.fan]

theorem inner_restart_occupancy (c : SquareWitnessSelector.Config) :
    innerOccupancy (SquareOuterMachine.restart c)=innerOccupancy c := by
  simp only [innerOccupancy,SquareOuterMachine.restart,SquareWitnessSelector.restart,
    SquareWitnessSelector.candidate,FieldRootScanDrainMachine.occupancy,FieldRootScanBankMachine.localOccupancy]

theorem outer_witness_tail (c : SquareOuterMachine.Config) (x : K) (xs : List K)
    (h : SquareOuterMachine.witness c=x::xs) :
    occupancy (SquareOuterMachine.setWitness c xs)≤occupancy c := by
  unfold SquareOuterMachine.witness at h
  rw [occupancy_split (SquareOuterMachine.setWitness c xs),occupancy_split c]
  change innerOccupancy (SquareWitnessSelector.setCandidate c.inner xs)+(SquareOuterMachine.candidate c).length+
    c.scratch.length+c.out.length≤_
  rw [inner_v_write]
  unfold innerOccupancy
  rw [h]
  simp only [List.length_cons]
  omega

set_option maxHeartbeats 650000 in
theorem outer_occupancy_step (c : SquareOuterMachine.Config) :
    occupancy (SquareOuterMachine.step c) ≤ occupancy c+5 := by
  generalize hp : c.phase=p
  cases p with
  | seed =>
    simp only [SquareOuterMachine.step,hp]
    split <;> simp only [outer_phase_occupancy,outer_modulus_occupancy] <;> omega
  | replace x =>
    simp only [SquareOuterMachine.step,hp,outer_phase_occupancy,outer_modulus_occupancy]
    omega
  | zero =>
    rw [SquareOuterMachine.step,hp]
    change occupancy (SquareOuterMachine.setCandidate c (0::SquareOuterMachine.candidate c))≤_
    rw [outer_y_write,occupancy_split c]
    simp only [List.length_cons]
    omega
  | test =>
    have hs := inner_occupancy_step c.inner
    have hy := inner_y_word_step c.inner
    simp only [SquareOuterMachine.step,hp]
    split
    · split
      · simp only [outer_phase_occupancy]
        omega
      · rename_i b bs h
        simp only [occupancy_split]
        change innerOccupancy {c.inner with out := bs}+(SquareOuterMachine.candidate c).length+
          c.scratch.length+c.out.length≤_
        simp only [innerOccupancy,SquareWitnessSelector.candidate]
        rw [h]
        simp only [List.length_cons]
        omega
    · simp only [occupancy_split,SquareOuterMachine.candidate]
      omega
  | clear =>
    simp only [SquareOuterMachine.step,hp]
    split
    · simp only [outer_phase_occupancy]
      omega
    · rename_i b bs h
      exact (outer_witness_tail c b bs h).trans (Nat.le_add_right _ _)
  | advance =>
    have hi := iterator_stack_step (SquareOuterMachine.iterView c)
    simp only [SquareOuterMachine.step,hp]
    split
    · simp only [outer_phase_occupancy]
      omega
    · simp only [occupancy_split]
      change innerOccupancy (SquareOuterMachine.restart c.inner)+(SquareOuterMachine.candidate c).length+
        c.scratch.length+c.out.length≤_
      rw [inner_restart_occupancy]
      omega
    · simp only [occupancy_split]
      change innerOccupancy (SquareWitnessSelector.setY c.inner
        (TernaryIterator.step (SquareOuterMachine.iterView c)).word)+
        (TernaryIterator.step (SquareOuterMachine.iterView c)).word.length+
        (TernaryIterator.step (SquareOuterMachine.iterView c)).work.length+c.out.length≤_
      rw [inner_y_occupancy]
      simp only [SquareOuterMachine.iterView] at hi ⊢
      omega
  | _ =>
    simp only [SquareOuterMachine.step,hp]
    try split
    all_goals simp_all [occupancy_split,SquareOuterMachine.candidate]
    first | done | omega

theorem outer_occupancy_run (n : ℕ) (c : SquareOuterMachine.Config) :
    occupancy (SquareOuterMachine.run n c) ≤ occupancy c+5*n := by
  induction n generalizing c with
  | zero => simp only [SquareOuterMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [SquareOuterMachine.run]
    have h := ih (SquareOuterMachine.step c)
    have hs := outer_occupancy_step c
    omega

theorem outer_start_occupancy (m x : List K) : occupancy (SquareOuterMachine.start m x)=0 := rfl

theorem outer_start_run_occupancy (n : ℕ) (m x : List K) :
    occupancy (SquareOuterMachine.run n (SquareOuterMachine.start m x))≤5*n := by
  simpa only [outer_start_occupancy, Nat.zero_add] using
    outer_occupancy_run n (SquareOuterMachine.start m x)

end Patience.Orders.Query.FieldSquareDrainMachine
