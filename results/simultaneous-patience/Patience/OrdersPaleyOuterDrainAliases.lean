module
public import Patience.OrdersPaleyOuterDrainCorrect

/-! # Named owners and empty placeholders in the actual Paley wrapper -/
@[expose] public section
namespace Patience.Orders.Query.PaleyOuterDrainMachine

def placeholders (c : Body) : Prop :=
  c.left.count=[] ∧ c.right.count=[] ∧ c.field.mdl.degree=[] ∧
    c.field.dif.left=[] ∧ c.field.dif.right=[]

theorem source_start_placeholders (n : List Unit) (xs ys : List Bool) :
    placeholders (DecodedPaleyQueryMachine.start n xs ys) := by
  repeat' constructor

theorem source_step_placeholders (c : Body) (h : placeholders c) :
    placeholders (DecodedPaleyQueryMachine.step c) := by
  generalize hp : c.phase=p
  cases p <;> simp only [DecodedPaleyQueryMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [placeholders,DecodedPaleyQueryMachine.decoderWrite,DecodedPaleyQueryMachine.fieldWrite]

theorem source_run_placeholders (n : ℕ) (c : Body) (h : placeholders c) :
    placeholders (DecodedPaleyQueryMachine.run n c) := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih (DecodedPaleyQueryMachine.step c) (source_step_placeholders c h)

theorem cleaned_placeholders (c : Body) (h : placeholders c) : placeholders (cleaned c) := by
  have hl := (PaleyDecoderDrainMachine.nested_decoder_drain c.left).2.2.1
  have hr := (PaleyDecoderDrainMachine.nested_decoder_drain c.right).2.2.1
  rcases h with ⟨hc,hd,hf,hx,hy⟩
  exact ⟨hl.trans hc,hr.trans hd,hf,hx,hy⟩

def actualOuterOccupancy (c : Body) : ℕ :=
  (PaleyDecoderDrainMachine.occupancy c.left-c.left.count.length)+
  (PaleyDecoderDrainMachine.occupancy c.right-c.right.count.length)+
  c.degree.source.length+c.degree.scratch.length+c.degree.copyA.length+c.degree.copyB.length+
  c.out.length

theorem price_exact (c : Body) : price c=actualOuterOccupancy c+33 := by
  have hl := PaleyDecoderDrainMachine.nested_cost_exact c.left
  have hr := PaleyDecoderDrainMachine.nested_cost_exact c.right
  unfold price actualOuterOccupancy
  unfold PaleyDecoderDrainMachine.occupancy at hl hr ⊢
  omega

/-- Every actually owned outer bank is empty after the checked cleanup;
unowned aliased views are not traversed, and FullField is untouched. -/
theorem cleaned_all_outer (c : Body) :
    (∀ b : PaleyDecoderDrainMachine.Bank, b≠.count →
      PaleyDecoderDrainMachine.get b (cleaned c).left=[] ∧
      PaleyDecoderDrainMachine.get b (cleaned c).right=[]) ∧
    (∀ b : DegreeBank, getDegree b (cleaned c)=[]) ∧
    (cleaned c).out=[] ∧ (cleaned c).field=c.field := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro b h
    exact ⟨(PaleyDecoderDrainMachine.nested_decoder_drain c.left).2.1 b h,
      (PaleyDecoderDrainMachine.nested_decoder_drain c.right).2.1 b h⟩
  · intro b
    cases b <;> rfl

/-- One concrete reachable outer cleanup. Its cost is charged to the
physical symbols actually present in the 31 owned banks at entry, plus
33 finite control/empty-bank observations. No FullField-internal
occupancy or complete restart is claimed. -/
theorem cleanup_after_source_run (n : ℕ) (d : List Unit) (xs ys : List Bool) :
    let c := DecodedPaleyQueryMachine.run n (DecodedPaleyQueryMachine.start d xs ys)
    ∃ k≤actualOuterOccupancy c+33, run k (start c)=⟨.done,cleaned c⟩ ∧ placeholders (cleaned c) := by
  let c := DecodedPaleyQueryMachine.run n (DecodedPaleyQueryMachine.start d xs ys)
  obtain ⟨k,hk,h⟩ := drain_outer c
  rw [price_exact] at hk
  exact ⟨k,hk,h,cleaned_placeholders c
    (source_run_placeholders n _ (source_start_placeholders d xs ys))⟩

end Patience.Orders.Query.PaleyOuterDrainMachine
