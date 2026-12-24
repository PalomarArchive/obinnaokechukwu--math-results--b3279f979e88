module
public import Patience.OrdersRadixHeadFinishShape
public import Patience.OrdersDividerRestartCorrect

/-! # Finite-only mixed-radix numeric rearming
The exact old head shape, the two high-zero trims, and the physical
tail moves put both original divider frames into a data-empty state.
The restart command changes only finite control registers. Installing
a new prepared divisor and factor is a separate input action.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorNumericRearmMachine

open Patience.Orders.Binary

abbrev Body := RadixFactorHeadMachine.Config

def narrowed (c : Body) (l r : List Bool) : Body :=
  {TensorRemainderPairMachine.write false (TensorRemainderPairMachine.write true c l) r with
    divisor := []}

def routed (c : Body) (l r : List Bool) : Body :=
  TensorTailRoutePairMachine.cleaned (narrowed c l r)

def metadata (c : Body) : Body :=
  { c with
    phase := .reverseRaw true
    divL := DividerRestartMachine.resetControl c.divL
    divR := DividerRestartMachine.resetControl c.divR }

theorem routed_shape (c : Body) (a b l r : List Bool)
    (h : RadixFactorHeadMachine.numericFrame c a b) :
    (routed c l r).divL=RadixFactorHeadMachine.terminalDivider [] ∧
    (routed c l r).divR=RadixFactorHeadMachine.terminalDivider [] ∧
    (routed c l r).rawL=l ∧ (routed c l r).rawR=r ∧
    (routed c l r).divisor=[] ∧ (routed c l r).work=[] ∧ (routed c l r).factor=c.factor := by
  rcases h with ⟨hL,hR,hW,_,_⟩
  change {c.divL with remainder := []}=RadixFactorHeadMachine.terminalDivider [] ∧
    {c.divR with remainder := []}=RadixFactorHeadMachine.terminalDivider [] ∧
    l=l ∧ r=r ∧ []=[] ∧ c.work=[] ∧ c.factor=c.factor
  rw [hL,hR]
  exact ⟨rfl,rfl,rfl,rfl,rfl,hW,rfl⟩

theorem restart_numeric (c : Body) (a b l r : List Bool)
    (h : RadixFactorHeadMachine.numericFrame c a b) :
    let z := metadata (routed c l r)
    z.divL=DivisionMachine.start [] [] ∧ z.divR=DivisionMachine.start [] [] ∧
    z.phase=.reverseRaw true ∧ z.rawL=l ∧ z.rawR=r ∧ z.divisor=[] ∧ z.work=[] ∧ z.factor=c.factor := by
  rcases routed_shape c a b l r h with ⟨hL,hR,hx,hy,hd,hw,hf⟩
  change DividerRestartMachine.resetControl (routed c l r).divL=DivisionMachine.start [] [] ∧
    DividerRestartMachine.resetControl (routed c l r).divR=DivisionMachine.start [] [] ∧ _
  rw [hL,hR]
  exact ⟨rfl,rfl,rfl,hx,hy,hd,hw,hf⟩

/-- Once the freshly parsed physical divisor/tag are supplied separately,
this exact numerical frame has the original head's input metadata.
No installed factor payload is assumed to arise from the old factor. -/
theorem rearmed_shape_with_parsed_record (c : Body) (a b l r d : List Bool) (f : Factor)
    (h : RadixFactorHeadMachine.numericFrame c a b) :
    { metadata (routed c l r) with
      divisor := d
      factor := FactorDispatchMachine.start f [] [] } =
      RadixFactorHeadMachine.start f l r d := by
  rcases restart_numeric c a b l r h with ⟨hL,hR,hp,hx,hy,_,hw,_⟩
  change RadixFactorHeadMachine.Config.mk (metadata (routed c l r)).phase (metadata (routed c l r)).rawL
    (metadata (routed c l r)).rawR d (metadata (routed c l r)).divL (metadata (routed c l r)).divR
    (metadata (routed c l r)).work (FactorDispatchMachine.start f [] [])=_
  rw [hL,hR,hp,hx,hy,hw]
  rfl

/-- The next numeric frame is reached by the real pad trim/divisor
drain, the two physical tail moves, and then metadata rearming.
The constituent executions intentionally stay separately named. -/
theorem numeric_restart_stages {w i j d : ℕ} (hi : i<2^w) (hj : j<2^w)
    (acc : Bool) (src : List TensorStreamMachine.Symbol) (c : Body)
    (hf : RadixFactorHeadMachine.numericFrame c (bits (w+1) i) (bits (w+1) j))
    (hd : c.divisor=bits (w+1) d) :
    let l := bits w i
    let r := bits w j
    (∃ n≤TensorRemainderPairMachine.price w,
      TensorRemainderPairMachine.run n (TensorRemainderPairMachine.start acc src c)=
        ⟨.done,acc,src,narrowed c l r,[]⟩) ∧
    (∃ k≤4*w+4, TensorTailRoutePairMachine.run k (TensorTailRoutePairMachine.before true (narrowed c l r))=
      TensorTailRoutePairMachine.before false (TensorTailRoutePairMachine.after true (narrowed c l r))) ∧
    (∃ m≤4*w+4, TensorTailRoutePairMachine.run m
      (TensorTailRoutePairMachine.before false (TensorTailRoutePairMachine.after true (narrowed c l r)))=
        ⟨.done,routed c l r,[]⟩) := by
  rcases hf with ⟨hL,hR,_,hx,hy⟩
  have hl : c.divL.remainder=bits (w+1) i := congrArg (·.remainder) hL
  have hr : c.divR.remainder=bits (w+1) j := congrArg (·.remainder) hR
  have hp := TensorRemainderPairMachine.exact_head_banks hi hj acc src c hl hr hd
  have tL : (narrowed c (bits w i) (bits w j)).divL.remainder=bits w i := rfl
  have tR : (narrowed c (bits w i) (bits w j)).divR.remainder=bits w j := rfl
  obtain ⟨h1,h2,_⟩ := TensorTailRoutePairMachine.exact_tail_routes
    (narrowed c (bits w i) (bits w j)) i j tL tR
  change c.rawL=[] at hx
  change c.rawR=[] at hy
  have hx' : (narrowed c (bits w i) (bits w j)).rawL=[] := hx
  have hy' : (narrowed c (bits w i) (bits w j)).rawR=[] := hy
  rw [hx',List.length_nil,Nat.zero_add] at h1
  rw [hy',List.length_nil,Nat.zero_add] at h2
  exact ⟨hp,h1,h2⟩

end Patience.Orders.Query.TensorNumericRearmMachine
