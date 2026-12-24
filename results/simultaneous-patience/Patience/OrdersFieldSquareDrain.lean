module
public import Patience.OrdersFieldSquareBanksCorrect

/-! # Actual nested square selector cleanup
The four staged RootScan drains act on the actual inner scan owner.
The outer phase then visits the six two-selector banks physically.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldSquareDrainMachine

open Patience.Orders.FieldSearch

inductive Phase where
  | gate (sub : FieldRootScanDrainMachine.Phase)
  | localBanks (label : Option FieldSquareBankMachine.Bank)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum FieldRootScanDrainMachine.Phase
    (Option FieldSquareBankMachine.Bank))
  | .gate q => some (.inl q)
  | .localBanks b => some (.inr b)
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : SquareOuterMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × SquareOuterMachine.Control

def control (c : Config) : Control := ⟨c.phase,SquareOuterMachine.control c.body⟩

def placeGate (host : SquareOuterMachine.Config) (p : FieldRootScanDrainMachine.Config) : Config :=
  ⟨.gate p.phase,{host with inner := {host.inner with scan := p.body}}⟩

def placeLocal (q : FieldSquareBankMachine.Config) : Config := ⟨.localBanks q.current,q.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .gate .done => {c with phase := .localBanks (some .v)}
  | .gate q => placeGate c.body (FieldRootScanDrainMachine.step ⟨q,c.body.inner.scan⟩)
  | .localBanks none => {c with phase := .done}
  | .localBanks (some b) => placeLocal (FieldSquareBankMachine.step ⟨some b,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : SquareOuterMachine.Config) : Config :=
  placeGate c (FieldRootScanDrainMachine.start c.inner.scan)

def afterSquare (c : SquareOuterMachine.Config) : Config :=
  placeGate c (FieldRootScanDrainMachine.afterSquare c.inner.scan)

def afterChildren (c : SquareOuterMachine.Config) : Config :=
  placeGate c (FieldRootScanDrainMachine.afterChildren c.inner.scan)

def afterGate (c : SquareOuterMachine.Config) : Config :=
  placeGate c (FieldRootScanDrainMachine.afterGate c.inner.scan)

def scanCleaned (c : SquareOuterMachine.Config) : SquareOuterMachine.Config :=
  {c with inner := {c.inner with scan := FieldRootScanDrainMachine.cleaned c.inner.scan}}

def afterScan (c : SquareOuterMachine.Config) : Config :=
  placeLocal (FieldSquareBankMachine.start (scanCleaned c))

def cleaned (c : SquareOuterMachine.Config) : SquareOuterMachine.Config :=
  FieldSquareBankMachine.eraseFor FieldSquareBankMachine.inventory (scanCleaned c)

def occupancy (c : SquareOuterMachine.Config) : ℕ :=
  FieldRootScanDrainMachine.occupancy c.inner.scan+FieldSquareBankMachine.localOccupancy c

theorem done_stable (n : ℕ) (z : FieldRootScanDrainMachine.Config) (h : z.phase=.done) :
    FieldRootScanDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [FieldRootScanDrainMachine.run,FieldRootScanDrainMachine.step,h] using ih

theorem gate_lift (n : ℕ) (host : SquareOuterMachine.Config)
    (z q : FieldRootScanDrainMachine.Config) (h : FieldRootScanDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeGate host z)=placeGate host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeGate host) h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg (placeGate host) ((done_stable (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (FieldRootScanDrainMachine.step z) h
      have he : step (placeGate host z)=placeGate host (FieldRootScanDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem local_lift (n : ℕ) (z q : FieldSquareBankMachine.Config)
    (h : FieldSquareBankMachine.run n z=q) :
    ∃ k≤n, run k (placeLocal z)=placeLocal q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeLocal h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldSquareBankMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldSquareBankMachine.run,FieldSquareBankMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg placeLocal ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldSquareBankMachine.step z) h
      have he : step (placeLocal z)=placeLocal (FieldSquareBankMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem square_stage (c : SquareOuterMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.inner.scan.gate.square+18,
      run n (start c)=afterSquare c := by
  obtain ⟨n,hn,h⟩ := FieldRootScanDrainMachine.square_stage c.inner.scan
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem multiple_stage (c : SquareOuterMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.inner.scan.gate.multiple+18,
      run n (afterSquare c)=afterChildren c := by
  obtain ⟨n,hn,h⟩ := FieldRootScanDrainMachine.multiple_stage c.inner.scan
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem gate_local_stage (c : SquareOuterMachine.Config) :
    ∃ n≤FieldRootGateBankMachine.localOccupancy c.inner.scan.gate+8,
      run n (afterChildren c)=afterGate c := by
  obtain ⟨n,hn,h⟩ := FieldRootScanDrainMachine.gate_local_stage c.inner.scan
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

set_option maxHeartbeats 600000 in
theorem scan_local_stage (c : SquareOuterMachine.Config) :
    ∃ n≤FieldRootScanBankMachine.localOccupancy c.inner.scan+9,
      run n (afterGate c)=afterScan c := by
  obtain ⟨n,hn,h⟩ := FieldRootScanDrainMachine.scan_local_stage c.inner.scan
  obtain ⟨k,hk,e⟩ := gate_lift n c _ _ h
  have hh : run 1 (placeGate c ⟨.done,FieldRootScanDrainMachine.cleaned c.inner.scan⟩)=afterScan c := rfl
  refine ⟨k+1,by omega,?_⟩
  rw [run_add k 1]
  change run 1 (run k (placeGate c (FieldRootScanDrainMachine.afterGate c.inner.scan)))=_
  rw [e,hh]

set_option maxHeartbeats 600000 in
theorem local_stage (c : SquareOuterMachine.Config) :
    ∃ m≤FieldSquareBankMachine.localOccupancy (scanCleaned c)+7,
      run m (afterScan c)=⟨.done,cleaned c⟩ := by
  let g := scanCleaned c
  let after : FieldSquareBankMachine.Config := ⟨none,cleaned c⟩
  have hb : FieldSquareBankMachine.run (FieldSquareBankMachine.costFor
      FieldSquareBankMachine.inventory g) (FieldSquareBankMachine.start g)=after :=
    (FieldSquareBankMachine.bank_drain g).1
  obtain ⟨m,hm,e⟩ := local_lift _ _ after hb
  have h3 : run 1 (placeLocal after)=⟨.done,cleaned c⟩ := rfl
  rw [FieldSquareBankMachine.inventory_cost] at hm
  change m≤FieldSquareBankMachine.localOccupancy (scanCleaned c)+6 at hm
  refine ⟨m+1,by omega,?_⟩
  change run (m+1) (placeLocal (FieldSquareBankMachine.start g))=_
  rw [run_add m 1,e,h3]

end Patience.Orders.Query.FieldSquareDrainMachine
