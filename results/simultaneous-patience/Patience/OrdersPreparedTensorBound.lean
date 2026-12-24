module
public import Patience.OrdersPreparedTensorTrace
public import Patience.OrdersPaleyRetireSourceBudget

/-! # Bound actual head retirement by earlier physical head steps
Count the degree as the parser builds it, then the same degree and the
two physical local input stacks in pending dispatch, then the actual
retirement inventory of the selected running branch. No raw input,
divisor, or unparsed stream is added by a free phase transition.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorPreparedTrace

def fixedOccupancy (c : FixedFactorMachine.Config) : ℕ :=
  c.left.length+c.right.length+c.out.length

theorem fixed_step_occupancy (c : FixedFactorMachine.Config) :
    fixedOccupancy (FixedFactorMachine.step c)≤fixedOccupancy c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [FixedFactorMachine.step,hp]
  all_goals try split
  all_goals simp_all [fixedOccupancy]
  all_goals omega

def factorOccupancy : FactorDispatchMachine.Config → ℕ
  | .pending _ ds xs ys => ds.length+xs.length+ys.length
  | .fixed ds c => ds.length+fixedOccupancy c
  | .paley c => PaleyAllOwnedDrainMachine.occupancy c

theorem retire_charge_le (c : FactorDispatchMachine.Config) :
    retirementCost c≤factorOccupancy c+152 := by
  cases c <;> simp only [retirementCost,factorOccupancy,FixedFactorRetireMachine.price,fixedOccupancy]
  all_goals omega

theorem dispatch_occupancy_step (c : FactorDispatchMachine.Config) :
    factorOccupancy (FactorDispatchMachine.step c)≤factorOccupancy c+8 := by
  cases c with
  | pending t ds xs ys =>
    cases t with
    | fixed t => simp only [factorOccupancy,FactorDispatchMachine.step,fixedOccupancy,
        FixedFactorMachine.start,List.length_nil]; omega
    | paley => simp only [factorOccupancy,FactorDispatchMachine.step,
        PaleyAllOwnedDrainMachine.start_occupancy]; omega
  | fixed ds c =>
    have h := fixed_step_occupancy c
    simp only [factorOccupancy,FactorDispatchMachine.step]
    omega
  | paley c =>
    exact PaleyAllOwnedDrainMachine.occupancy_step c

theorem local_input_occupancy (b x : Bool) (c : FactorDispatchMachine.Config) :
    factorOccupancy (RadixFactorHeadMachine.putLocal b x c)≤factorOccupancy c+1 := by
  cases c <;> cases b <;> simp [RadixFactorHeadMachine.putLocal,factorOccupancy] <;> omega

theorem radix_occupancy_step (c : RadixFactorHeadMachine.Config) :
    factorOccupancy (RadixFactorHeadMachine.step c).factor≤factorOccupancy c.factor+8 := by
  generalize hp : c.phase=p
  cases p <;> simp only [RadixFactorHeadMachine.step,hp]
  all_goals try split
  all_goals try simp only [RadixFactorHeadMachine.setRaw,RadixFactorHeadMachine.setDividend,
    RadixFactorHeadMachine.setDivBank,RadixFactorHeadMachine.divWrite,RadixFactorHeadMachine.setQuotient]
  all_goals try split
  all_goals first
    | exact dispatch_occupancy_step c.factor
    | exact (local_input_occupancy _ _ c.factor).trans (by omega)
    | exact Nat.le_add_right _ _

theorem reader_degree_step (c : TensorStreamMachine.Config) :
    (TensorStreamMachine.step c).degree.length≤c.degree.length+1 := by
  generalize hp : c.phase=p
  generalize hs : c.source=s
  cases p <;> cases s <;> simp [TensorStreamMachine.step,hp,hs]
  all_goals cases ‹TensorStreamMachine.Symbol› <;> simp

def headOccupancy : TensorStreamHeadMachine.Config → ℕ
  | .load _ _ _ c | .exhausted _ _ _ c => c.degree.length
  | .head _ _ c | .ready _ _ c => factorOccupancy c.factor

theorem stream_head_occupancy_step (c : TensorStreamHeadMachine.Config) :
    headOccupancy (TensorStreamHeadMachine.step c)≤headOccupancy c+8 := by
  cases c with
  | load s xs ys c =>
    have h := reader_degree_step c
    simp only [TensorStreamHeadMachine.step]
    split <;> simp only [headOccupancy,TensorStreamHeadMachine.activate,factorOccupancy,List.length_nil]
    all_goals omega
  | head s src c =>
    have h := radix_occupancy_step c
    simp only [TensorStreamHeadMachine.step]
    split
    · split <;> simp only [headOccupancy] <;> omega
    · exact h
  | ready s src c => exact Nat.le_add_right _ _
  | exhausted s xs ys c => exact Nat.le_add_right _ _

theorem stream_head_occupancy_run (n : ℕ) (c : TensorStreamHeadMachine.Config) :
    headOccupancy (TensorStreamHeadMachine.run n c)≤headOccupancy c+8*n := by
  induction n generalizing c with
  | zero => simp only [TensorStreamHeadMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [TensorStreamHeadMachine.run]
    have h := ih (TensorStreamHeadMachine.step c)
    have hs := stream_head_occupancy_step c
    omega

theorem iteration_retirement_bound {w : ℕ} {s : Bool} {f : Factor} {fs : List Factor}
    {i j : ℕ} {z : Body} (h : Iteration w s f fs i j z) :
    retirementCost z.factor≤8*TensorStreamHeadMachine.price w f+152 := by
  obtain ⟨n,hn,he⟩ := h.head
  have hs := stream_head_occupancy_run n (load w s (f::fs) i j)
  rw [he] at hs
  change factorOccupancy z.factor≤0+8*n at hs
  have hr := retire_charge_le z.factor
  omega


def recordStepBound (w : ℕ) (f : Factor) : ℕ :=
  fixedCharge w f+8*TensorStreamHeadMachine.price w f+152

def preparedStepBound (w : ℕ) (fs : List Factor) : ℕ :=
  2+(fs.map (recordStepBound w)).sum

theorem prepared_step_bound_cons (w : ℕ) (f : Factor) (fs : List Factor) :
    preparedStepBound w (f::fs)=recordStepBound w f+preparedStepBound w fs := by
  simp only [preparedStepBound,List.map_cons,List.sum_cons]
  omega

theorem iteration_static_bound {w : ℕ} {s : Bool} {f : Factor} {fs : List Factor}
    {i j : ℕ} {z : Body} (h : Iteration w s f fs i j z) :
    iterationTicks h≤recordStepBound w f := by
  unfold recordStepBound
  have ha := iteration_ticks_bound h
  have hb := iteration_retirement_bound h
  omega

theorem clocked_static_bound {w : ℕ} {s : Bool} {fs : List Factor}
    {i j : ℕ} {b : Bool} {ticks : ℕ} (h : Clocked w s fs i j b ticks) :
    ticks≤preparedStepBound w fs := by
  induction h with
  | nil s i j stop => exact phase_clock_bound stop
  | cons s f fs i j z head tail ih =>
    rw [prepared_step_bound_cons]
    exact Nat.add_le_add (iteration_static_bound head) ih

/-- All staged steps of the existing source-sign computation on a
physically prepared factor stream, with no data-dependent cost term. -/
theorem prepared_source_sign_bounded {w : ℕ} (hw : 3<2^w) (fs : List Factor)
    (hF : width fs<2^w) (i j : Fin (width fs)) :
    ∃ ticks≤preparedStepBound w fs, Clocked w true fs i.val j.val (binaryTensor w fs i.val j.val).1 ticks := by
  obtain ⟨_,n,_,_,h⟩ := prepared_source_sign_clocked hw fs hF i j
  exact ⟨n,clocked_static_bound h,h⟩

end Patience.Orders.Query.TensorPreparedTrace
