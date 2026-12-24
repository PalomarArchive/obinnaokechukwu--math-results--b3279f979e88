module
public import Patience.OrdersRecipeTourWrapMachine
public import Patience.OrdersCostNumbered

/-! # Exact physical numbered game action
A theorem-only adapter: the actual label-machine output is the encoding of the
original actionIndex inverse. No physical reconstruction of proof payloads is
needed. The action's finite tag and bounded number fields remain as bit stacks. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeNumberedAction

open Patience.Orders.Binary Patience.TourBorder

theorem numbered_label {w k p rr : ℕ} (i : Fin (squareSize k p))
    (hrr : rr=(k+1)*(k+1)) (hr : k+1<2^w) (hp : p<2^w) (hi : i.val<2^w)
    (hs : rr<2^w) (hw : 2<2^w) :
    (labelRun w (k+1) rr p i).1=rawAction ((actionIndex k p).symm i) := by
  subst rr
  let x := (actionIndex k p).symm i
  have hh : rawCode (k+1) p (rawAction x)=i.val := by
    rw [rawCode_eq]
    exact congrArg Fin.val ((actionIndex k p).apply_symm_apply i)
  rw [(labelRun_spec w (k+1) p i (Nat.succ_pos _) hr hp hi hs hw).1,←hh,label_code]

theorem physical_numbered_action {w k p rr : ℕ} (i : Fin (squareSize k p))
    (hrr : rr=(k+1)*(k+1)) (hr : k+1<2^w) (hp : p<2^w) (hi : i.val<2^w)
    (hs : rr<2^w) (hw : 2<2^w) :
    ∃ z, RecipeLabelMachine.Within (RecipeLabelMachine.price w)
      (RecipeLabelMachine.start (bits w (k+1)) (bits w rr) (bits w p) (bits w i)) z ∧
      RecipeLabelMachine.result z=some (RecipeLabelMachine.encode w
        (rawAction ((actionIndex k p).symm i))) := by
  obtain ⟨z,hz,h⟩ := RecipeLabelMachine.physical_labelRun (Nat.succ_pos k) hr hs hp hi hw
  exact ⟨z,hz,h.trans (congrArg (fun v => some (RecipeLabelMachine.encode w v)) (numbered_label i hrr hr hp hi hs hw))⟩

end Patience.Orders.Query.RecipeNumberedAction
