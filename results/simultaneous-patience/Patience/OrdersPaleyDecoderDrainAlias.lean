module
public import Patience.OrdersPaleyDecoderDrainOccupancy

/-! # Embedded decoder inventory omits the aliased degree placeholder
When a decoder runs inside DecodedPaleyQueryMachine, its degree input
physically resides in one of the parent's fanout banks. This finite
schedule skips the embedded count field; the actual fanout owner is
handled separately by the enclosing cleanup.
-/
@[expose] public section
namespace Patience.Orders.Query.PaleyDecoderDrainMachine

def nestedNext : Bank → Option Bank
  | .input => some .dividend
  | b => next b

def nestedInventory : List Bank := [.input,.dividend,.divisor,.quotient,.remainder,.saved,.packet,
  .inputSub,.originalSub,.differenceSub,.outputSub,.work,.out]

def nestedStep (c : Config) : Config :=
  match c.current with
  | none => c
  | some b =>
    match get b c.body with
    | [] => {c with current := nestedNext b}
    | _::xs => {c with body := set b c.body xs}

def nestedRun : ℕ → Config → Config
  | 0,c => c
  | n+1,c => nestedRun n (nestedStep c)

theorem nestedRun_add (m n : ℕ) (c : Config) : nestedRun (m+n) c=nestedRun n (nestedRun m c) := by
  induction m generalizing c with
  | zero => simp [nestedRun]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem nested_drain_one (b : Bank) (c : PaleyAddressDecodeMachine.Config) (xs : List (Symbol b))
    (h : get b c=xs) : nestedRun (xs.length+1) ⟨some b,c⟩=⟨nestedNext b,set b c []⟩ := by
  induction xs generalizing c with
  | nil =>
    have e : set b c []=c := by rw [←h,set_get_self]
    simp only [List.length_nil,nestedRun,nestedStep,h,e]
  | cons x xs ih =>
    have e := ih (set b c xs) (get_set_self b c xs)
    rw [set_set_self] at e
    rw [List.length_cons]
    change nestedRun (xs.length+1) (nestedStep ⟨some b,c⟩)=_
    simpa only [nestedStep,h] using e

def nestedScheduled : Option Bank → List Bank → Prop
  | label,[] => label=none
  | label,b::bs => label=some b ∧ nestedScheduled (nestedNext b) bs

theorem lift_nested_schedule (bs : List Bank) (label : Option Bank) (c : PaleyAddressDecodeMachine.Config)
    (hn : bs.Nodup) (hs : nestedScheduled label bs) :
    nestedRun (costFor bs c) ⟨label,c⟩=⟨none,eraseFor bs c⟩ := by
  induction bs generalizing label c with
  | nil =>
    change label=none at hs
    subst label
    rfl
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨he,hrest⟩ := hs
    subst label
    have el := nested_drain_one b c (get b c) rfl
    have er := ih (nestedNext b) (set b c []) ht hrest
    rw [cost_other bs b hb] at er
    simp only [costFor,eraseFor]
    rw [nestedRun_add ((get b c).length+1) (costFor bs c),el,er]

theorem nested_inventory_iff (b : Bank) : b∈nestedInventory ↔ b≠.count := by cases b <;> decide

theorem nested_inventory_unique : nestedInventory.Nodup := by decide

theorem nested_inventory_scheduled : nestedScheduled (some .input) nestedInventory := by
  simp [nestedInventory,nestedScheduled,nestedNext,next]

theorem nested_cost_exact (c : PaleyAddressDecodeMachine.Config) :
    costFor nestedInventory c+c.count.length=occupancy c+13 := by
  simp only [costFor,nestedInventory,get,Symbol,occupancy,divisionOccupancy,innerOccupancy]
  omega

/-- Drain the 13 physically owned stacks in a parent-embedded decoder
view. The degree placeholder stays untouched, and every other stack
including the conditional subtractor's four stacks is emptied. -/
theorem nested_decoder_drain (c : PaleyAddressDecodeMachine.Config) :
    nestedRun (costFor nestedInventory c) (start c)=⟨none,eraseFor nestedInventory c⟩ ∧
      (∀ b : Bank, b≠.count → get b (eraseFor nestedInventory c)=[]) ∧
      (eraseFor nestedInventory c).count=c.count ∧
      PaleyAddressDecodeMachine.control (eraseFor nestedInventory c)=PaleyAddressDecodeMachine.control c := by
  refine ⟨lift_nested_schedule nestedInventory (some .input) c nested_inventory_unique nested_inventory_scheduled,
    ?_,?_,erase_preserves_control nestedInventory c⟩
  · intro b hb
    simp only [get_erase,(nested_inventory_iff b).mpr hb,ite_true]
  · change get .count (eraseFor nestedInventory c)=get .count c
    simp [get_erase,nested_inventory_iff]

end Patience.Orders.Query.PaleyDecoderDrainMachine
