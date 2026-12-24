module
public import Patience.OrdersCostGame

/-! # Pass the binary physical labels to the original typed payoff
This conversion is by tagged constructors; its proof arguments carry the
bounds and are erased. No numerical division is repeated after labelRun. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary TourBorder

theorem gridBounds {k p u g : ℕ} (h : ∃ x : TourAction k p,rawAction x=.grid u g) :
    u<k+1 ∧ g<k+1 := by
  obtain ⟨x,hx⟩ := h
  rcases x with _|⟨⟨⟩⟩|⟨(((⟨i,j⟩|j)|d)|⟨⟩)⟩ <;> simp [rawAction] at hx
  rcases hx with ⟨rfl,rfl⟩
  exact ⟨i.isLt,j.isLt⟩

theorem pinBound {k p g : ℕ} (h : ∃ x : TourAction k p,rawAction x=.pin g) :
    g<k+1 := by
  obtain ⟨x,hx⟩ := h
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> simp [rawAction] at hx
  exact hx ▸ j.isLt

theorem padBound {k p u : ℕ} (h : ∃ x : TourAction k p,rawAction x=.pad u) :
    u<p := by
  obtain ⟨x,hx⟩ := h
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> simp [rawAction] at hx
  exact hx ▸ d.isLt

def restore {k p : ℕ} : (y : RawAction) → (∃ x : TourAction k p,rawAction x=y) → TourAction k p
  | .outside,_ => none
  | .left,_ => some (.inl ())
  | .grid u g,h => some (.inr (.inl (.inl (.inl (⟨u,(gridBounds h).1⟩,⟨g,(gridBounds h).2⟩)))))
  | .pin g,h => some (.inr (.inl (.inl (.inr ⟨g,pinBound h⟩))))
  | .pad u,h => some (.inr (.inl (.inr ⟨u,padBound h⟩)))
  | .right,_ => some (.inr (.inr ()))

theorem restore_of_action {k p : ℕ} (x : TourAction k p) (hx : ∃ b : TourAction k p,rawAction b=rawAction x) :
    restore (rawAction x) hx=x := by
  rcases x with _|⟨⟨⟩⟩|⟨(((⟨i,j⟩|j)|d)|⟨⟩)⟩ <;> rfl

private theorem restore_congr {k p : ℕ} {y z : RawAction} (e : y=z)
    (hy : ∃ b : TourAction k p,rawAction b=y) (hz : ∃ b : TourAction k p,rawAction b=z) :
    restore y hy=restore z hz := by subst z; rfl

/-- Lift the decoder proved at integer addresses to the exact equivalence used
by squarePayoff. The result retains the decoder's numeric charge. -/
def numberedActionRun (w k p rr : ℕ) (i : Fin (squareSize k p))
    (hrr : rr=(k+1)*(k+1)) (hr : k+1<2^w) (hp : p<2^w) (hi : i.val<2^w)
    (hs : rr<2^w) (hw : 2<2^w) : TourAction k p × ℕ :=
  let v := labelRun w (k+1) rr p i
  let x := (actionIndex k p).symm i
  have he : v.1=rawAction x := by
    change (labelRun w (k+1) rr p i).1=_
    rw [hrr]
    have hv := (labelRun_spec w (k+1) p i (Nat.succ_pos _) hr hp hi (hrr ▸ hs) hw).1
    have hh : rawCode (k+1) p (rawAction x)=i.val := by
      rw [rawCode_eq]
      exact congrArg Fin.val ((actionIndex k p).apply_symm_apply i)
    rw [hv,←hh,label_code]
  (restore v.1 ⟨x,he.symm⟩,v.2)

theorem numberedActionRun_spec (w k p rr : ℕ) (i : Fin (squareSize k p))
    (hrr : rr=(k+1)*(k+1)) (hr : k+1<2^w) (hp : p<2^w) (hi : i.val<2^w)
    (hs : rr<2^w) (hw : 2<2^w) :
    (numberedActionRun w k p rr i hrr hr hp hi hs hw).1=(actionIndex k p).symm i ∧
    (numberedActionRun w k p rr i hrr hr hp hi hs hw).2≤labelPrice w := by
  subst rr
  obtain ⟨hv,hc⟩ := labelRun_spec w (k+1) p i (Nat.succ_pos _) hr hp hi hs hw
  let x := (actionIndex k p).symm i
  have hh : rawCode (k+1) p (rawAction x)=i.val := by
    rw [rawCode_eq]
    exact congrArg Fin.val ((actionIndex k p).apply_symm_apply i)
  have hz : (labelRun w (k+1) ((k+1)*(k+1)) p i).1=rawAction x := by rw [hv,←hh,label_code]
  refine ⟨?_,hc⟩
  unfold numberedActionRun
  exact (restore_congr hz _ ⟨x,rfl⟩).trans (restore_of_action x ⟨x,rfl⟩)

end Patience.Orders.Query
