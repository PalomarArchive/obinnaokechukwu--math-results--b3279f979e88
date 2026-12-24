module
public import Patience.OrdersFieldRootScanBanksCorrect

/-! # Actual nested RootScan cleanup
This finite wrapper physically lifts the three RootGate drain phases
into the real RootScan gate subtree, then drains the seven local
RootScan owner stacks. The gate index alias has one owner: the
enclosing index.copyA bank.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldRootScanDrainMachine

open Patience.Orders.FieldSearch

inductive Phase where
  | gate (sub : FieldRootGateDrainMachine.Phase)
  | localBanks (label : Option FieldRootScanBankMachine.Bank)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum FieldRootGateDrainMachine.Phase
    (Option FieldRootScanBankMachine.Bank))
  | .gate q => some (.inl q)
  | .localBanks b => some (.inr b)
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : RootScanMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × RootScanMachine.Control

def control (c : Config) : Control := ⟨c.phase,RootScanMachine.control c.body⟩

def placeGate (host : RootScanMachine.Config) (p : FieldRootGateDrainMachine.Config) : Config :=
  ⟨.gate p.phase,{host with gate := p.body}⟩

def placeLocal (q : FieldRootScanBankMachine.Config) : Config := ⟨.localBanks q.current,q.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .gate .done => {c with phase := .localBanks (some .indexSource)}
  | .gate q => placeGate c.body (FieldRootGateDrainMachine.step ⟨q,c.body.gate⟩)
  | .localBanks none => {c with phase := .done}
  | .localBanks (some b) => placeLocal (FieldRootScanBankMachine.step ⟨some b,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : RootScanMachine.Config) : Config := placeGate c (FieldRootGateDrainMachine.start c.gate)

def squareCleaned (c : RootScanMachine.Config) : RootGateMachine.Config :=
  FieldRootGateDrainMachine.childCleaned true c.gate

def afterSquare (c : RootScanMachine.Config) : Config :=
  placeGate c (FieldRootGateDrainMachine.placeChild false (squareCleaned c)
    (FieldProductGateDrainMachine.start (squareCleaned c).multiple))

def afterChildren (c : RootScanMachine.Config) : Config :=
  placeGate c (FieldRootGateDrainMachine.placeLocal
    (FieldRootGateBankMachine.start (FieldRootGateDrainMachine.childrenCleaned c.gate)))

def gateCleaned (c : RootScanMachine.Config) : RootScanMachine.Config :=
  {c with gate := FieldRootGateDrainMachine.cleaned c.gate}

def afterGate (c : RootScanMachine.Config) : Config := placeLocal (FieldRootScanBankMachine.start (gateCleaned c))

def cleaned (c : RootScanMachine.Config) : RootScanMachine.Config :=
  FieldRootScanBankMachine.eraseFor FieldRootScanBankMachine.inventory (gateCleaned c)

def occupancy (c : RootScanMachine.Config) : ℕ :=
  FieldRootGateDrainMachine.occupancy c.gate+FieldRootScanBankMachine.localOccupancy c

theorem done_stable (n : ℕ) (z : FieldRootGateDrainMachine.Config) (h : z.phase=.done) :
    FieldRootGateDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [FieldRootGateDrainMachine.run,FieldRootGateDrainMachine.step,h] using ih

theorem gate_lift (n : ℕ) (host : RootScanMachine.Config)
    (z q : FieldRootGateDrainMachine.Config) (h : FieldRootGateDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeGate host z)=placeGate host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeGate host) h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg (placeGate host) ((done_stable (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (FieldRootGateDrainMachine.step z) h
      have he : step (placeGate host z)=placeGate host (FieldRootGateDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem local_lift (n : ℕ) (z q : FieldRootScanBankMachine.Config)
    (h : FieldRootScanBankMachine.run n z=q) :
    ∃ k≤n, run k (placeLocal z)=placeLocal q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeLocal h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldRootScanBankMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldRootScanBankMachine.run,FieldRootScanBankMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg placeLocal ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldRootScanBankMachine.step z) h
      have he : step (placeLocal z)=placeLocal (FieldRootScanBankMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem square_stage (c : RootScanMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.gate.square+18, run n (start c)=afterSquare c := by
  obtain ⟨n,hn,h⟩ := FieldRootGateDrainMachine.child_stage true c.gate
  simp only [FieldRootGateDrainMachine.child,ite_true] at hn
  simp only [ite_true] at h
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

set_option maxHeartbeats 550000 in
theorem multiple_stage (c : RootScanMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.gate.multiple+18, run n (afterSquare c)=afterChildren c := by
  obtain ⟨n,hn,h⟩ := FieldRootGateDrainMachine.child_stage false (squareCleaned c)
  simp only [FieldRootGateDrainMachine.child,ite_false,Bool.false_eq_true,squareCleaned,
    FieldRootGateDrainMachine.multiple_unchanged_after_square] at hn
  simp only [ite_false,Bool.false_eq_true] at h
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

set_option maxHeartbeats 660000 in
theorem gate_local_stage (c : RootScanMachine.Config) :
    ∃ n≤FieldRootGateBankMachine.localOccupancy c.gate+8, run n (afterChildren c)=afterGate c := by
  let g := FieldRootGateDrainMachine.childrenCleaned c.gate
  obtain ⟨n,hn,h⟩ := FieldRootGateDrainMachine.local_stage g
  have hl : FieldRootGateBankMachine.localOccupancy g=FieldRootGateBankMachine.localOccupancy c.gate := by
    simp only [g,FieldRootGateDrainMachine.childrenCleaned,FieldRootGateDrainMachine.local_occupancy_childCleaned]
  rw [hl] at hn
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  have hh : run 1 (placeGate c ⟨.done,FieldRootGateBankMachine.eraseFor FieldRootGateBankMachine.inventory g⟩)=
      afterGate c := rfl
  refine ⟨k+1,by omega,?_⟩
  rw [run_add k 1]
  change run 1 (run k (placeGate c (FieldRootGateDrainMachine.placeLocal (FieldRootGateBankMachine.start g))))=_
  rw [e,hh]

theorem local_occupancy_gateCleaned (c : RootScanMachine.Config) :
    FieldRootScanBankMachine.localOccupancy (gateCleaned c)=FieldRootScanBankMachine.localOccupancy c := by
  simp only [FieldRootScanBankMachine.localOccupancy,gateCleaned]

set_option maxHeartbeats 550000 in
theorem scan_local_stage (c : RootScanMachine.Config) :
    ∃ m≤FieldRootScanBankMachine.localOccupancy c+8, run m (afterGate c)=⟨.done,cleaned c⟩ := by
  let g := gateCleaned c
  let after : FieldRootScanBankMachine.Config := ⟨none,cleaned c⟩
  have hb : FieldRootScanBankMachine.run (FieldRootScanBankMachine.costFor
      FieldRootScanBankMachine.inventory g) (FieldRootScanBankMachine.start g)=after :=
    (FieldRootScanBankMachine.bank_drain g).1
  obtain ⟨m,hm,h2⟩ := local_lift _ _ after hb
  have h3 : run 1 (placeLocal after)=⟨.done,cleaned c⟩ := rfl
  rw [FieldRootScanBankMachine.inventory_cost,local_occupancy_gateCleaned] at hm
  refine ⟨m+1,by omega,?_⟩
  change run (m+1) (placeLocal (FieldRootScanBankMachine.start g))=_
  rw [run_add m 1,h2,h3]

end Patience.Orders.Query.FieldRootScanDrainMachine
