module
public import Patience.OrdersFieldRootGateBanksCorrect

/-! # Actual nested RootGate scratch cleanup
The two previously verified ProductGate controllers are lifted over
the existing square/multiple frames, followed by the six actual
RootGate-owned banks. Persistent operand/index sources are retained.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldRootGateDrainMachine

open Patience.Orders.FieldSearch

inductive Phase where
  | child (square : Bool) (label : Option FieldProductGateDrainMachine.Bank)
  | localBanks (label : Option FieldRootGateBankMachine.Bank)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum (Bool × Option FieldProductGateDrainMachine.Bank)
    (Option FieldRootGateBankMachine.Bank))
  | .child s b => some (.inl (s,b))
  | .localBanks b => some (.inr b)
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  body : RootGateMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × RootGateMachine.Control

def control (c : Config) : Control := ⟨c.phase,RootGateMachine.control c.body⟩

def child (s : Bool) (c : RootGateMachine.Config) : ProductGateMachine.Config :=
  if s then c.square else c.multiple

def writeChild (s : Bool) (c : RootGateMachine.Config) (q : ProductGateMachine.Config) :
    RootGateMachine.Config :=
  if s then {c with square := q} else {c with multiple := q}

def placeChild (s : Bool) (host : RootGateMachine.Config)
    (p : FieldProductGateDrainMachine.Config) : Config :=
  ⟨.child s p.current,writeChild s host p.body⟩

def placeLocal (q : FieldRootGateBankMachine.Config) : Config := ⟨.localBanks q.current,q.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .child true none =>
    placeChild false c.body (FieldProductGateDrainMachine.start c.body.multiple)
  | .child false none => {c with phase := .localBanks (some .yScratch)}
  | .child s (some b) =>
    placeChild s c.body (FieldProductGateDrainMachine.step ⟨some b,child s c.body⟩)
  | .localBanks none => {c with phase := .done}
  | .localBanks (some b) => placeLocal (FieldRootGateBankMachine.step ⟨some b,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : RootGateMachine.Config) : Config := placeChild true c (FieldProductGateDrainMachine.start c.square)

def childCleaned (s : Bool) (c : RootGateMachine.Config) : RootGateMachine.Config :=
  writeChild s c (FieldProductGateDrainMachine.eraseFor FieldProductGateDrainMachine.inventory (child s c))

def childrenCleaned (c : RootGateMachine.Config) : RootGateMachine.Config := childCleaned false (childCleaned true c)

def cleaned (c : RootGateMachine.Config) : RootGateMachine.Config :=
  FieldRootGateBankMachine.eraseFor FieldRootGateBankMachine.inventory (childrenCleaned c)

def occupancy (c : RootGateMachine.Config) : ℕ :=
  FieldProductGateDrainMachine.occupancy c.square+FieldProductGateDrainMachine.occupancy c.multiple+
    FieldRootGateBankMachine.localOccupancy c

theorem child_read_write (s : Bool) (c : RootGateMachine.Config) (q : ProductGateMachine.Config) :
    child s (writeChild s c q)=q := by cases s <;> rfl

theorem child_write_twice (s : Bool) (c : RootGateMachine.Config) (p q : ProductGateMachine.Config) :
    writeChild s (writeChild s c p) q=writeChild s c q := by cases s <;> rfl

theorem child_write_self (s : Bool) (c : RootGateMachine.Config) : writeChild s c (child s c)=c := by
  cases c; cases s <;> rfl

theorem child_lift (n : ℕ) (s : Bool) (host : RootGateMachine.Config)
    (z q : FieldProductGateDrainMachine.Config) (h : FieldProductGateDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeChild s host z)=placeChild s host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeChild s host) h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldProductGateDrainMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldProductGateDrainMachine.run,FieldProductGateDrainMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg (placeChild s host) ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldProductGateDrainMachine.step z) h
      have he : step (placeChild s host z)=placeChild s host (FieldProductGateDrainMachine.step z) := by
        cases z
        cases hz
        cases s <;> simp only [placeChild,step,child_read_write,FieldProductGateDrainMachine.step] <;>
          split <;> simp only [child_write_twice]
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem local_lift (n : ℕ) (z q : FieldRootGateBankMachine.Config)
    (h : FieldRootGateBankMachine.run n z=q) :
    ∃ k≤n, run k (placeLocal z)=placeLocal q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeLocal h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldRootGateBankMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldRootGateBankMachine.run,FieldRootGateBankMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg placeLocal ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldRootGateBankMachine.step z) h
      have he : step (placeLocal z)=placeLocal (FieldRootGateBankMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem after_child (s : Bool) (c : RootGateMachine.Config) :
    run 1 (⟨.child s none,c⟩ : Config) =
      if s then placeChild false c (FieldProductGateDrainMachine.start c.multiple)
      else placeLocal (FieldRootGateBankMachine.start c) := by cases s <;> rfl

set_option maxHeartbeats 650000 in
theorem child_stage (s : Bool) (c : RootGateMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy (child s c)+18,
      run n (placeChild s c (FieldProductGateDrainMachine.start (child s c))) =
        if s then placeChild false (childCleaned s c) (FieldProductGateDrainMachine.start (childCleaned s c).multiple)
        else placeLocal (FieldRootGateBankMachine.start (childCleaned s c)) := by
  let d := childCleaned s c
  let g := FieldProductGateDrainMachine.start (child s c)
  let q : FieldProductGateDrainMachine.Config :=
    ⟨none,FieldProductGateDrainMachine.eraseFor FieldProductGateDrainMachine.inventory (child s c)⟩
  have hg : FieldProductGateDrainMachine.run (FieldProductGateDrainMachine.costFor
      FieldProductGateDrainMachine.inventory (child s c)) g=q :=
    (FieldProductGateDrainMachine.gate_drain (child s c)).1
  obtain ⟨n,hn,h0⟩ := child_lift _ s c g q hg
  have h1 : placeChild s c q=⟨.child s none,d⟩ := rfl
  rw [FieldProductGateDrainMachine.inventory_cost] at hn
  refine ⟨n+1,by omega,?_⟩
  change run (n+1) (placeChild s c g)=_
  rw [run_add n 1,h0,h1,after_child]

set_option maxHeartbeats 550000 in
theorem local_stage (c : RootGateMachine.Config) :
    ∃ m≤FieldRootGateBankMachine.localOccupancy c+7,
      run m (placeLocal (FieldRootGateBankMachine.start c)) =
        ⟨.done,FieldRootGateBankMachine.eraseFor FieldRootGateBankMachine.inventory c⟩ := by
  let after : FieldRootGateBankMachine.Config :=
    ⟨none,FieldRootGateBankMachine.eraseFor FieldRootGateBankMachine.inventory c⟩
  have hb : FieldRootGateBankMachine.run (FieldRootGateBankMachine.costFor
      FieldRootGateBankMachine.inventory c) (FieldRootGateBankMachine.start c)=after :=
    (FieldRootGateBankMachine.bank_drain c).1
  obtain ⟨m,hm,h2⟩ := local_lift _ _ after hb
  have h3 : run 1 (placeLocal after)=
      ⟨.done,FieldRootGateBankMachine.eraseFor FieldRootGateBankMachine.inventory c⟩ := rfl
  rw [FieldRootGateBankMachine.inventory_cost] at hm
  refine ⟨m+1,by omega,?_⟩
  rw [run_add m 1,h2,h3]

theorem local_occupancy_childCleaned (s : Bool) (c : RootGateMachine.Config) :
    FieldRootGateBankMachine.localOccupancy (childCleaned s c)=FieldRootGateBankMachine.localOccupancy c := by
  cases s <;> simp [FieldRootGateBankMachine.localOccupancy,childCleaned,writeChild]

theorem multiple_unchanged_after_square (c : RootGateMachine.Config) : (childCleaned true c).multiple=c.multiple := by
  simp only [childCleaned,writeChild,ite_true]

end Patience.Orders.Query.FieldRootGateDrainMachine
