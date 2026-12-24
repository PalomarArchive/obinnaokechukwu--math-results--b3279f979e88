module
public import Patience.OrdersRectangleRawTraceTM2
public import Patience.OrdersRectangleReceiptScoreTM2
public import Patience.OrdersRecipeTranscriptPrefixTM2
public import Patience.OrdersPreparedTensorFinite
public import Patience.OrdersStackRegisterLinker

/-! # Literal banks of the final rectangular standard core
The transcript aliases the entire existing trace view, the real prepared
factor stream, and the shortened template. The score aliases its real
prefix frame and score scratch. Registers are finite products; lifting a
child over that product has unchanged physical clock and bank counts. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFinalCoreLayout
open Turing Patience.Orders.Binary
open StackLinker StackRegisterLinker
abbrev H := RectangleGeometryTraceTM2.Bank
abbrev Prefix := RecipeTranscriptPrefixTM2.Bank
abbrev Tensor := PreparedTensorReadTM2.Bank
abbrev Read := Prefix ⊕ Tensor
abbrev Score := RectangleReceiptScoreTM2.Score
abbrev K := RecipeLabelTM2.Kind
abbrev Bank := H ⊕ (Read ⊕ Score)
abbrev Register := RecipeTranscriptPrefixTM2.Register × PreparedTensorReadTM2.Register
abbrev ReadAlphabet : Read → Type
  | .inl k => RecipeTranscriptPrefixTM2.Alphabet k
  | .inr k => PreparedTensorReadTM2.Alphabet k
abbrev Alphabet : Bank → Type
  | .inl k => RectangleGeometryTraceTM2.Alphabet k
  | .inr (.inl k) => ReadAlphabet k
  | .inr (.inr _) => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (H ⊕ (Read ⊕ Score)))

def rawReg : RegisterView (Option Bool) Register :=
  ⟨fun v => v.1.2,fun v => ((none,v),none),fun _ => rfl⟩
theorem default_register : (default : Register)=rawReg.put none := rfl

def headLayout : Layout RectangleGeometryTraceTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def scoreSlot : RectangleReceiptScoreTM2.Bank → Bank
  | .inl k => .inl k
  | .inr k => .inr (.inr k)
def scoreLayout : Layout RectangleReceiptScoreTM2.Alphabet Alphabet :=
  ⟨⟨scoreSlot,by intro a b h;rcases a with (a|a) <;> rcases b with (b|b) <;> cases h <;> rfl⟩,
    fun k => match k with | .inl _ | .inr _ => Equiv.refl _⟩

inductive Port | trace (b : RecipeTourTraceTM2.Bank) | stream | template
deriving DecidableEq
def port : Read → Option Port
  | .inl (.trace t) => some (.trace t)
  | .inl (.copy .original) => some .stream
  | .inl .template => some .template
  | _ => none
def fromPort : Port → Read
  | .trace k => .inl (.trace k)
  | .stream => .inl (.copy .original)
  | .template => .inl .template
def portHead (a b : K) : Port → H
  | .trace k => RectangleGeometryTraceTM2.traceSlot a b k
  | .stream => RectangleGeometryTraceTM2.prepared
  | .template => RectangleGeometryTraceTM2.template

theorem port_head_inj (a b : K) : Function.Injective (portHead a b) := by
  intro x y h
  cases x with
  | trace u =>
    cases y with
    | trace v => exact congrArg _ (RectangleGeometryTraceTM2.record_layout_injective a b h)
    | stream => exact False.elim ((RectangleGeometryTraceTM2.trace_owners_disjoint a b u).2.2.1 h)
    | template => exact False.elim ((RectangleGeometryTraceTM2.trace_owners_disjoint a b u).2.1 h)
  | stream =>
    cases y with
    | trace v => exact False.elim ((RectangleGeometryTraceTM2.trace_owners_disjoint a b v).2.2.1 h.symm)
    | stream => rfl
    | template => cases h
  | template =>
    cases y with
    | trace v => exact False.elim ((RectangleGeometryTraceTM2.trace_owners_disjoint a b v).2.1 h.symm)
    | stream => cases h
    | template => rfl
theorem port_inverse (k : Read) (p : Port) (h : port k=some p) : fromPort p=k := by
  rcases k with (k|k)
  · cases k with
    | copy b =>
      cases b <;> cases h
      rfl
    | trace _ => cases h; rfl
    | template => cases h; rfl
    | _ => cases h
  · cases h

def readSlot (a b : K) (k : Read) : Bank :=
  match port k with
  | none => .inr (.inl k)
  | some p => .inl (portHead a b p)

theorem read_slot_inj (a b : K) : Function.Injective (readSlot a b) := by
  intro k l h
  unfold readSlot at h
  cases hk : port k <;> cases hl : port l <;> rw [hk,hl] at h
  · exact Sum.inl_injective (Sum.inr_injective h)
  · cases h
  · cases h
  · exact (port_inverse k _ hk).symm.trans ((congrArg fromPort (port_head_inj a b (Sum.inl_injective h))).trans
      (port_inverse l _ hl))

def readLayout (a b : K) : Layout ReadAlphabet Alphabet :=
  ⟨⟨readSlot a b,read_slot_inj a b⟩,fun k => by
    rcases k with (k|k)
    · cases k with
      | trace k => exact (RectangleGeometryTraceTM2.traceLayout a b).symbols k
      | copy k => cases k <;> exact Equiv.refl _
      | _ => exact Equiv.refl _
    · exact Equiv.refl _⟩

def expand (s : RectangleGeometryTraceTM2.Stacks) : Stacks
  | .inl b => s b
  | .inr _ => []
abbrev rawSlot (k : RectangleRawSimpleTM2.Bank) : Bank :=
  .inl (.inl (RectanglePreparedGeometryTM2.simpleBank k))
def rawLayout : Layout RectangleRawSimpleTM2.Alphabet Alphabet :=
  ⟨⟨rawSlot,fun _ _ h => RectangleRawCapTM2.Bank.raw.inj
    (RectangleRawPreparedTM2.Bank.raw.inj (Sum.inl_injective (Sum.inl_injective (Sum.inl_injective h))))⟩,
    fun _ => Equiv.refl _⟩

def Outcome := Bool ⊕ Bool
instance : Finite Outcome := inferInstanceAs (Finite (Bool ⊕ Bool))
def outBank : Outcome → Bank
  | .inl b => .inl (.inl (RectanglePreparedGeometryTM2.outputBank b))
  | .inr b => scoreSlot (RectangleReceiptScoreTM2.outBank b)
def outSymbols : (o : Outcome) → Alphabet (outBank o) ≃ Bool
  | .inl b => by cases b <;> exact Equiv.refl Bool
  | .inr b => (scoreLayout.symbols (RectangleReceiptScoreTM2.outBank b)).symm.trans
      (RectangleReceiptScoreTM2.output_symbols b).symm

noncomputable instance banks : Fintype Bank := inferInstanceAs (Fintype (H ⊕ (Read ⊕ Score)))

noncomputable instance symbols (k : Bank) : Fintype (Alphabet k) := by
  rcases k with (k|((k|k)|k))
  · exact RectangleGeometryTraceTM2.bankSymbols k
  · cases k <;> infer_instance
  · exact PreparedTensorReadTM2.bankSymbols k
  · exact inferInstanceAs (Fintype Bool)

end Patience.Orders.Query.RectangleFinalCoreLayout
