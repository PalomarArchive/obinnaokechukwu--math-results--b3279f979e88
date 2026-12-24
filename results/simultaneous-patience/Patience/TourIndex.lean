module

public import Patience.TourEdges
public import Mathlib.Algebra.BigOperators.Fin

/-! # Flattening the Euler tour and labelling the Hadamard columns
Stages are concatenated in increasing order by the finite-sigma equivalence.
For a departure from `g`, the destination is ranked after deleting `g`,
so that the nonconstant sign columns are assigned in increasing order.
-/

@[expose] public section
namespace Patience.Tour
open Finset
noncomputable section

/-- Stage `a+1` of the complete graph on `k+1` vertices. -/
def width (k : ℕ) (a : Fin k) := 2*(k-(a:ℕ))

def length (k : ℕ) := ∑ a : Fin k, width k a

def stages (k : ℕ) : (Σ a : Fin k, Fin (width k a)) ≃
    {p : ℕ × ℕ // admissiblePhase (k+1) p.1 p.2} where
  toFun p := ⟨((p.1:ℕ)+1,(p.2:ℕ)), by
    obtain ⟨a,t⟩ := p
    have ha := a.isLt
    have ht := t.isLt
    simp only [width] at ht
    exact ⟨by omega,by omega,by simpa using ht⟩⟩
  invFun p := ⟨⟨p.1.1-1, by have := p.2.2.1; have := p.2.1; omega⟩,
    ⟨p.1.2, by
      have ht := p.2.2.2
      have ha := p.2.1
      simp only [width]
      omega⟩⟩
  left_inv p := by rcases p with ⟨⟨a,ha⟩,⟨t,ht⟩⟩; rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (by have := p.2.1; dsimp; omega) rfl

/-- Each nonloop edge corresponds to a nonconstant column rank and a group. -/
def columnRank (k : ℕ) :
    {e : ℕ × ℕ // admissibleArrow (k+1) e.1 e.2} ≃ Fin k × Fin (k+1) where
  toFun e := (⟨if e.1.2 < e.1.1 then e.1.2 else e.1.2 - 1, by
                obtain ⟨hi,hj,hne⟩ := e.2
                split <;> omega⟩, ⟨e.1.1,e.2.1⟩)
  invFun p := ⟨((p.2:ℕ),if (p.1:ℕ) < (p.2:ℕ) then p.1 else (p.1:ℕ)+1), by
    have hc := p.1.isLt
    have hg := p.2.isLt
    unfold admissibleArrow
    split <;> simp <;> omega⟩
  left_inv e := by
    apply Subtype.ext
    rcases e with ⟨⟨i,j⟩,hi,hj,hij⟩
    dsimp
    split_ifs <;> simp <;> omega
  right_inv p := by
    obtain ⟨c,g⟩ := p
    refine Prod.ext ?_ rfl
    apply Fin.ext
    dsimp
    split_ifs <;> omega

/-- The finite time-ordered list, presented as an equivalence to the nonloops. -/
def orderedArrows (k : ℕ) : Fin (length k) ≃
    {e : ℕ × ℕ // admissibleArrow (k+1) e.1 e.2} :=
  finSigmaFinEquiv.symm.trans ((stages k).trans (phaseEquivArrows (k+1)))

theorem length_eq (k : ℕ) : length k = (k+1)*k := by
  have h := Fintype.card_congr ((orderedArrows k).trans (columnRank k))
  simpa [Nat.mul_comm] using h

/-- Adjoin the constant column (index zero) in every group. -/
def addConstants (k : ℕ) :
    ((Fin k × Fin (k+1)) ⊕ Fin (k+1)) ≃ (Fin (k+1) × Fin (k+1)) where
  toFun := Sum.elim (fun p => (p.1.succ,p.2)) (fun g => (0,g))
  invFun p := if h : (p.1:ℕ)=0 then Sum.inr p.2 else
    Sum.inl (⟨(p.1:ℕ)-1, by have := p.1.isLt; omega⟩,p.2)
  left_inv x := by rcases x with ⟨i,g⟩|g <;> simp [Sum.elim]
  right_inv p := by
    rcases p with ⟨⟨j,hj⟩,g⟩
    dsimp
    split_ifs <;> refine Prod.ext ?_ rfl <;> apply Fin.ext <;> dsimp [Sum.elim] <;> omega

/-- Labelling for the grouped Hadamard frame; the first component is the
within-group column and the second its supporting group. -/
def labels (k : ℕ) : (Fin (length k) ⊕ Fin (k+1)) ≃ (Fin (k+1) × Fin (k+1)) :=
  (((orderedArrows k).trans (columnRank k)).sumCongr (Equiv.refl _)).trans (addConstants k)

theorem labels_constant (k : ℕ) (g : Fin (k+1)) : labels k (.inr g) = (0,g) := rfl

theorem labels_departure (k : ℕ) (t : Fin (length k)) :
    ((labels k (.inl t)).2 : ℕ) = (orderedArrows k t).1.1 := rfl

end
end Patience.Tour
