module
public import Patience.OrdersFieldModulusBanksCorrect

/-! # Actual nested counted modulus cleanup
The two verified ProductScan drain phases are lifted into the actual
all-degree/split-factor/row subtree.  Then the finite local schedule
visits the remaining 18 actual banks, including one W/U/V owner each.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldModulusDrainMachine

open Patience.Orders.FieldSearch

inductive Phase where
  | gate (sub : FieldProductScanDrainMachine.Phase)
  | localBanks (label : Option FieldModulusBankMachine.Bank)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum FieldProductScanDrainMachine.Phase
    (Option FieldModulusBankMachine.Bank))
  | .gate q => some (.inl q)
  | .localBanks b => some (.inr b)
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : CountedModulusMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × CountedModulusMachine.Control

def control (c : Config) : Control := ⟨c.phase,CountedModulusMachine.control c.body⟩

def placeGate (host : CountedModulusMachine.Config) (p : FieldProductScanDrainMachine.Config) : Config :=
  ⟨.gate p.phase,{host with scan := {host.scan with split := {host.scan.split with row := {host.scan.split.row with scan := p.body}}}}⟩

def placeLocal (q : FieldModulusBankMachine.Config) : Config := ⟨.localBanks q.current,q.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .gate .done => {c with phase := .localBanks (some .w)}
  | .gate q => placeGate c.body (FieldProductScanDrainMachine.step ⟨q,c.body.scan.split.row.scan⟩)
  | .localBanks none => {c with phase := .done}
  | .localBanks (some b) => placeLocal (FieldModulusBankMachine.step ⟨some b,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def sourceScan (c : CountedModulusMachine.Config) : ProductScanMachine.Config := c.scan.split.row.scan

def start (c : CountedModulusMachine.Config) : Config :=
  placeGate c (FieldProductScanDrainMachine.start (sourceScan c))

def afterChild (c : CountedModulusMachine.Config) : Config :=
  placeGate c (FieldProductScanDrainMachine.placeLocal
    (FieldProductScanBankMachine.start (FieldProductScanDrainMachine.gateCleaned (sourceScan c))))

def scanCleaned (c : CountedModulusMachine.Config) : CountedModulusMachine.Config :=
  {c with scan := {c.scan with split := {c.scan.split with
    row := {c.scan.split.row with scan := FieldProductScanDrainMachine.cleaned (sourceScan c)}}}}

def afterScan (c : CountedModulusMachine.Config) : Config :=
  placeLocal (FieldModulusBankMachine.start (scanCleaned c))

def cleaned (c : CountedModulusMachine.Config) : CountedModulusMachine.Config :=
  FieldModulusBankMachine.eraseFor FieldModulusBankMachine.inventory (scanCleaned c)

def occupancy (c : CountedModulusMachine.Config) : ℕ :=
  FieldProductScanDrainMachine.occupancy (sourceScan c)+FieldModulusBankMachine.localOccupancy c

theorem done_stable (n : ℕ) (z : FieldProductScanDrainMachine.Config) (h : z.phase=.done) :
    FieldProductScanDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [FieldProductScanDrainMachine.run,FieldProductScanDrainMachine.step,h] using ih

theorem gate_lift (n : ℕ) (host : CountedModulusMachine.Config)
    (z q : FieldProductScanDrainMachine.Config) (h : FieldProductScanDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeGate host z)=placeGate host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeGate host) h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg (placeGate host) ((done_stable (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (FieldProductScanDrainMachine.step z) h
      have he : step (placeGate host z)=placeGate host (FieldProductScanDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem local_lift (n : ℕ) (z q : FieldModulusBankMachine.Config)
    (h : FieldModulusBankMachine.run n z=q) :
    ∃ k≤n, run k (placeLocal z)=placeLocal q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeLocal h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldModulusBankMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldModulusBankMachine.run,FieldModulusBankMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg placeLocal ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldModulusBankMachine.step z) h
      have he : step (placeLocal z)=placeLocal (FieldModulusBankMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem child_stage (c : CountedModulusMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy (sourceScan c).gate+18,
      run n (start c)=afterChild c := by
  obtain ⟨n,hn,h⟩ := FieldProductScanDrainMachine.gate_to_local (sourceScan c)
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

set_option maxHeartbeats 750000 in
theorem scan_stage (c : CountedModulusMachine.Config) :
    ∃ n≤FieldProductScanBankMachine.localOccupancy (sourceScan c)+9,
      run n (afterChild c)=afterScan c := by
  let g := FieldProductScanDrainMachine.gateCleaned (sourceScan c)
  obtain ⟨n,hn,h⟩ := FieldProductScanDrainMachine.local_to_done g
  have he : FieldProductScanBankMachine.localOccupancy g=
      FieldProductScanBankMachine.localOccupancy (sourceScan c) :=
    FieldProductScanDrainMachine.local_occupancy_gateCleaned _
  rw [he] at hn
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  have hh : run 1 (placeGate c ⟨.done,FieldProductScanBankMachine.eraseFor FieldProductScanBankMachine.inventory g⟩)=
      afterScan c := rfl
  refine ⟨k+1,by omega,?_⟩
  rw [run_add k 1]
  change run 1 (run k (placeGate c (FieldProductScanDrainMachine.placeLocal
    (FieldProductScanBankMachine.start g))))=_
  rw [e,hh]

set_option maxHeartbeats 650000 in
theorem local_stage (c : CountedModulusMachine.Config) :
    ∃ m≤FieldModulusBankMachine.localOccupancy (scanCleaned c)+19,
      run m (afterScan c)=⟨.done,cleaned c⟩ := by
  let g := scanCleaned c
  let after : FieldModulusBankMachine.Config := ⟨none,cleaned c⟩
  have hb : FieldModulusBankMachine.run (FieldModulusBankMachine.costFor
      FieldModulusBankMachine.inventory g) (FieldModulusBankMachine.start g)=after :=
    (FieldModulusBankMachine.bank_drain g).1
  obtain ⟨m,hm,e⟩ := local_lift _ _ after hb
  have h3 : run 1 (placeLocal after)=⟨.done,cleaned c⟩ := rfl
  rw [FieldModulusBankMachine.inventory_cost] at hm
  change m≤FieldModulusBankMachine.localOccupancy (scanCleaned c)+18 at hm
  refine ⟨m+1,by omega,?_⟩
  change run (m+1) (placeLocal (FieldModulusBankMachine.start g))=_
  rw [run_add m 1,e,h3]

end Patience.Orders.Query.FieldModulusDrainMachine
