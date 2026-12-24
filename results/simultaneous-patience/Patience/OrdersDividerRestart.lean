module
public import Patience.OrdersPaleyDecoderDrainOccupancy

/-! # Physical execution and finite-control restart of the existing divider

The ten stored divider banks are already in the verified decoder-bank
inventory.  This standalone controller uses exactly that suffix of the
finite schedule and stops before the unused trit word labels. The
wrapper borrows the actual division frame; the synthetic view's non-
divider fields are all empty and never observed.
-/
@[expose] public section
namespace Patience.Orders.Query.DividerRestartMachine

open Patience.Orders.Binary

abbrev Bank := PaleyDecoderDrainMachine.Bank

def inventory : List Bank := [.dividend,.divisor,.quotient,.remainder,.saved,.packet,
  .inputSub,.originalSub,.differenceSub,.outputSub]

def view (c : DivisionMachine.Config) : PaleyAddressDecodeMachine.Config :=
  ⟨.invalid,[],[],c,[],[]⟩

def labels (target : Option Bank) : Option Bank → List Bank → Prop
  | label,[] => label=target
  | label,b::bs => label=some b ∧ labels target (PaleyDecoderDrainMachine.next b) bs

theorem schedule (bs : List Bank) (current target : Option Bank)
    (c : PaleyAddressDecodeMachine.Config) (hn : bs.Nodup) (h : labels target current bs) :
    PaleyDecoderDrainMachine.run (PaleyDecoderDrainMachine.costFor bs c) ⟨current,c⟩=
      ⟨target,PaleyDecoderDrainMachine.eraseFor bs c⟩ := by
  induction bs generalizing current c with
  | nil =>
    change current=target at h
    subst current
    rfl
  | cons b bs ih =>
    obtain ⟨hn0,hn1⟩ := List.nodup_cons.mp hn
    obtain ⟨hb,ht⟩ := h
    subst current
    have e1 := PaleyDecoderDrainMachine.drain_one b c (PaleyDecoderDrainMachine.get b c) rfl
    have e2 := ih (PaleyDecoderDrainMachine.next b) (PaleyDecoderDrainMachine.set b c []) hn1 ht
    rw [PaleyDecoderDrainMachine.cost_other bs b hn0] at e2
    simp only [PaleyDecoderDrainMachine.costFor,PaleyDecoderDrainMachine.eraseFor]
    rw [PaleyDecoderDrainMachine.run_add ((PaleyDecoderDrainMachine.get b c).length+1),e1,e2]

theorem inventory_unique : inventory.Nodup := by decide

theorem inventory_schedule : labels (some .work) (some .dividend) inventory := by
  simp [inventory,labels,PaleyDecoderDrainMachine.next]

theorem inventory_owners (b : Bank) :
    b∈inventory ↔ b≠.input ∧ b≠.count ∧ b≠.work ∧ b≠.out := by cases b <;> decide

def drained (c : DivisionMachine.Config) : DivisionMachine.Config :=
  (PaleyDecoderDrainMachine.eraseFor inventory (view c)).div

def dataEmpty (c : DivisionMachine.Config) : Prop :=
  c.dividend=[] ∧ c.divisor=[] ∧ c.quotient=[] ∧ c.remainder=[] ∧ c.saved=[] ∧ c.packet=[] ∧
    c.sub.input=[] ∧ c.sub.original=[] ∧ c.sub.difference=[] ∧ c.sub.output=[]

theorem owners_empty (c : DivisionMachine.Config) : dataEmpty (drained c) := by
  have h : ∀ b : Bank, b∈inventory →
      PaleyDecoderDrainMachine.get b (PaleyDecoderDrainMachine.eraseFor inventory (view c))=[] := by
    intro b hb
    simp only [PaleyDecoderDrainMachine.get_erase,hb,ite_true]
  exact ⟨h .dividend (by decide),h .divisor (by decide),h .quotient (by decide),h .remainder (by decide),
    h .saved (by decide),h .packet (by decide),h .inputSub (by decide),h .originalSub (by decide),
    h .differenceSub (by decide),h .outputSub (by decide)⟩

def price (c : DivisionMachine.Config) : ℕ := PaleyDecoderDrainMachine.costFor inventory (view c)

theorem price_exact (c : DivisionMachine.Config) :
    price c=PaleyDecoderDrainMachine.divisionOccupancy c+10 := by
  simp only [price,view,inventory,PaleyDecoderDrainMachine.costFor,PaleyDecoderDrainMachine.get,
    PaleyDecoderDrainMachine.Symbol,PaleyDecoderDrainMachine.divisionOccupancy,PaleyDecoderDrainMachine.innerOccupancy]
  omega

/-- Only metadata changes here. The data-empty proof is supplied by the ten
physical pop loops, not by this definition. -/
def resetControl (c : DivisionMachine.Config) : DivisionMachine.Config :=
  {c with pc := .initRead,sub := {c.sub with pc := .done}}

theorem initialize_correct (c : DivisionMachine.Config) (h : dataEmpty c) :
    resetControl c=DivisionMachine.start [] [] := by
  rcases c with ⟨p,d,s,q,r,sv,pk,⟨pp,si,so,sd,sx⟩⟩
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

theorem initialized_drained (c : DivisionMachine.Config) :
    resetControl (drained c)=DivisionMachine.start [] [] :=
  initialize_correct _ (owners_empty c)

inductive Phase where
  | bank (b : Bank) | done
deriving DecidableEq, Repr

instance : Finite Phase := Finite.of_injective
  (fun p => match p with | .bank b => some b | .done => none)
  (by intro a b h; cases a <;> cases b <;> simp_all)

structure Config where
  phase : Phase
  body : DivisionMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × DivisionMachine.Phase × ConditionalMachine.Control

def control (c : Config) : Control := ⟨c.phase,c.body.pc,c.body.sub.pc⟩

def step (c : Config) : Config :=
  match c.phase with
  | .done => c
  | .bank .work => ⟨.done,resetControl c.body⟩
  | .bank b =>
    let z := PaleyDecoderDrainMachine.step ⟨some b,view c.body⟩
    match z.current with
    | some q => ⟨.bank q,z.body.div⟩
    | none => ⟨.done,z.body.div⟩

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : DivisionMachine.Config) : Config := ⟨.bank .dividend,c⟩

end Patience.Orders.Query.DividerRestartMachine
