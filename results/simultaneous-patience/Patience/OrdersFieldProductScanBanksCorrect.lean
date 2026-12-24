module
public import Patience.OrdersFieldProductScanBanks

/-! # Exact inventory drain for the seven actual ProductScan local banks -/
@[expose] public section
namespace Patience.Orders.Query.FieldProductScanBankMachine

open Patience.Orders.FieldSearch

theorem get_set_self (b : Bank) (c : ProductScanMachine.Config) (xs : List (Symbol b)) :
    get b (set b c xs)=xs := by cases b <;> rfl

theorem set_get_self (b : Bank) (c : ProductScanMachine.Config) :
    set b c (get b c)=c := by
  rcases c with ⟨p,⟨q,tw,src,s,a,cb⟩,r,w,g,x,o⟩
  cases b <;> rfl

theorem set_set_self (b : Bank) (c : ProductScanMachine.Config) (xs ys : List (Symbol b)) :
    set b (set b c xs) ys=set b c ys := by cases b <;> rfl

theorem get_set_other (b a : Bank) (h : a≠b) (c : ProductScanMachine.Config) (xs : List (Symbol b)) :
    get a (set b c xs)=get a c := by
  cases b <;> cases a <;> first | rfl | exact False.elim (h rfl)

theorem set_preserves_control (b : Bank) (c : ProductScanMachine.Config) (xs : List (Symbol b)) :
    ProductScanMachine.control (set b c xs)=ProductScanMachine.control c := by
  cases b <;> rfl

theorem drain_one (b : Bank) (c : ProductScanMachine.Config) (xs : List (Symbol b))
    (h : get b c=xs) : run (xs.length+1) ⟨some b,c⟩=⟨next b,set b c []⟩ := by
  induction xs generalizing c with
  | nil =>
    have e : set b c []=c := by rw [←h,set_get_self]
    simp only [List.length_nil,run,step,h,e]
  | cons x xs ih =>
    have e := ih (set b c xs) (get_set_self b c xs)
    rw [set_set_self] at e
    rw [List.length_cons]
    change run (xs.length+1) (step ⟨some b,c⟩)=_
    simpa only [step,h] using e

def scheduled : Option Bank → List Bank → Prop
  | label,[] => label=none
  | label,b::bs => label=some b ∧ scheduled (next b) bs

def costFor : List Bank → ProductScanMachine.Config → ℕ
  | [],_ => 0
  | b::bs,c => (get b c).length+1+costFor bs c

def eraseFor : List Bank → ProductScanMachine.Config → ProductScanMachine.Config
  | [],c => c
  | b::bs,c => eraseFor bs (set b c [])

theorem cost_other (bs : List Bank) (b : Bank) (h : b∉bs) (c : ProductScanMachine.Config)
    (xs : List (Symbol b)) : costFor bs (set b c xs)=costFor bs c := by
  induction bs with
  | nil => rfl
  | cons a as ih =>
    have he : a≠b := by
      intro e
      apply h
      simpa only [e] using (List.mem_cons_self : b ∈ b::as)
    have ht : b∉as := fun hb => h (List.mem_cons_of_mem _ hb)
    simp only [costFor,get_set_other b a he,ih ht]

theorem lift_schedule (bs : List Bank) (label : Option Bank) (c : ProductScanMachine.Config)
    (hn : bs.Nodup) (hs : scheduled label bs) :
    run (costFor bs c) ⟨label,c⟩=⟨none,eraseFor bs c⟩ := by
  induction bs generalizing label c with
  | nil =>
    change label=none at hs
    subst label
    rfl
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨he,hrest⟩ := hs
    subst label
    have el := drain_one b c (get b c) rfl
    have er := ih (next b) (set b c []) ht hrest
    rw [cost_other bs b hb] at er
    simp only [costFor,eraseFor]
    rw [run_add ((get b c).length+1) (costFor bs c),el,er]

theorem get_erase (bs : List Bank) (a : Bank) (c : ProductScanMachine.Config) :
    get a (eraseFor bs c)=if a∈bs then [] else get a c := by
  induction bs generalizing c with
  | nil => simp [eraseFor]
  | cons b bs ih =>
    simp only [eraseFor,ih,List.mem_cons]
    by_cases h : a=b
    · subst a
      by_cases ht : b∈bs <;> simp [ht,get_set_self]
    · by_cases ht : a∈bs <;> simp [h,ht,get_set_other b a h]

theorem erase_preserves_control (bs : List Bank) (c : ProductScanMachine.Config) :
    ProductScanMachine.control (eraseFor bs c)=ProductScanMachine.control c := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [eraseFor,ih,set_preserves_control]

theorem inventory_complete (b : Bank) : b∈inventory := by cases b <;> decide

theorem inventory_unique : inventory.Nodup := by decide

theorem inventory_scheduled : scheduled (some .indexSource) inventory := by
  simp [inventory,scheduled,next]

/-- The exact cost of physically emptying every stored bank of this
ProductScan local slice is its input occupancy plus seven empty-bank checks. -/
theorem bank_drain (c : ProductScanMachine.Config) :
    run (costFor inventory c) (start c)=⟨none,eraseFor inventory c⟩ ∧
      (∀ b : Bank, get b (eraseFor inventory c)=[]) ∧
      ProductScanMachine.control (eraseFor inventory c)=ProductScanMachine.control c := by
  refine ⟨lift_schedule inventory (some .indexSource) c inventory_unique inventory_scheduled,?_,
    erase_preserves_control inventory c⟩
  intro b
  simp only [get_erase,inventory_complete b,ite_true]

def localOccupancy (c : ProductScanMachine.Config) : ℕ :=
  c.index.source.length+c.index.scratch.length+c.index.copyA.length+c.index.copyB.length+
    c.remaining.length+c.scratch.length+c.out.length

theorem inventory_cost (c : ProductScanMachine.Config) : costFor inventory c=localOccupancy c+7 := by
  simp only [costFor,inventory,get,Symbol,localOccupancy]
  omega

theorem set_preserves_gate (b : Bank) (c : ProductScanMachine.Config) (xs : List (Symbol b)) :
    (set b c xs).gate=c.gate := by cases b <;> rfl

theorem erase_preserves_gate (bs : List Bank) (c : ProductScanMachine.Config) :
    (eraseFor bs c).gate=c.gate := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [eraseFor,ih,set_preserves_gate]

end Patience.Orders.Query.FieldProductScanBankMachine
