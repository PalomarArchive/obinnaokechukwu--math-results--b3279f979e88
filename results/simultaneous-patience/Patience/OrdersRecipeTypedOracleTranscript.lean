module
public import Patience.OrdersRecipePreparedReadController

/-! # Exact physical typed Tour trace through its ordered oracle answers
From two already encoded original action labels, a stored order, one prepared
factor tape and a width template, execute source trace construction, move its
exact physical records, and execute every actual ordered tensor query. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTypedOracleTranscript

open Patience.Orders.Binary Patience.TourOracle Patience.TourBorder
abbrev Word := List Bool
abbrev T := RecipeTourTraceMachine.Config
abbrev Block := RecipeTourRecordsMachine.Block
abbrev Output := RecipePreparedReadController.Spent

/-- Actual typed labels feed the group-fit invariant of the raw machine. -/
theorem labelFits {k p : ℕ} (x : TourAction k p) :
    RecipeTourTraceMachine.fits (k+1) (rawAction x) := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> try trivial
  exact i.2.isLt

def price (u w : ℕ) (fs : List Factor) : ℕ :=
  RecipeTourTraceMachine.price u + 1 + RecipePreparedReadController.totalPrice u w fs

structure Executed (u w : ℕ) (fs : List Factor) (z : Word) (r : ℕ) (x y : RawAction)
    (xs : List Address) (o : Output) (n : ℕ) : Prop where
  stages : ∃ tg parked : T, ∃ b : Block, ∃ nt nr : ℕ,
    nt≤RecipeTourTraceMachine.price u ∧
    RecipeTourTraceMachine.run nt (RecipeTourTraceMachine.start (bits u r)
      (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y))=tg ∧
    RecipeTourRecordsMachine.step (.before tg)=.after b parked ∧
    RecipeTourRecordsMachine.view b=xs.map (RecipeTourFirstReadMachine.encode u) ∧
    RecipePreparedReadController.Complete u w fs xs z b o nr ∧
    nr≤RecipePreparedReadController.controllerPrice u w fs xs.length ∧
    n=nt+1+(PreparedTapeCopiesMachine.price (TensorStreamMachine.prepared w fs).length+1+nr)

theorem physical_typed_oracle {u w k p : ℕ} (hu : 3<2^u) (hw : 3<2^w) (hk : 2≤k)
    (hr : k+1<2^u) (fs : List Factor) (hF : width fs<2^w) (hW : width fs=k+1)
    (z : Word) (hz : z.length=w) (x y : TourAction k p) :
    ∃ n≤price u w fs, ∃ o : Output, Executed u w fs z (k+1) (rawAction x) (rawAction y) (trace x y) o n ∧
      o.bits=(trace x y).map (answerAt (oracle fs)) := by
  obtain ⟨g,⟨nt,hnt,hg⟩,he⟩ := RecipeTourTraceMachine.physical_rawTrace hr (labelFits x) (labelFits y) hu
  have hv := (rawTraceRun_spec hu hr x y).1
  unfold RecipeTourTraceMachine.source at he
  rw [hv] at he
  obtain ⟨b,parked,hb,hview⟩ := RecipeTourRecordsMachine.physical_handoff g _ he
  have hbs : RecipePreparedReadController.InBounds u fs (trace x y) := by
    intro a ha
    obtain ⟨hi,hj⟩ := trace_in_order hk x y a ha
    exact ⟨hi.trans hr,hj.trans hr,hW.symm ▸ hi,hW.symm ▸ hj⟩
  obtain ⟨nr,hnr,o,ho,ho'⟩ :=
    RecipePreparedReadController.physical_prepared_transcript hw fs hF z hz b _ hview hbs
  have hcharge := RecipePreparedReadController.total_charge hnr hview
  refine ⟨nt+1+(PreparedTapeCopiesMachine.price (TensorStreamMachine.prepared w fs).length+1+nr),
    ?_,o,⟨g,parked,b,nt,nr,hnt,hg,hb,hview,ho,hnr,rfl⟩,ho'⟩
  unfold price
  omega

end Patience.Orders.Query.RecipeTypedOracleTranscript
