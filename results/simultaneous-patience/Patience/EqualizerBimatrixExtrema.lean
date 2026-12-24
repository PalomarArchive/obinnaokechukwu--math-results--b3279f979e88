module
public import Patience.EqualizerBimatrixUpper
public import Patience.Extremal
/-! # Extrema of actual equilibrium costs for binary bimatrix games -/
open Matrix Set
namespace Patience.Bimatrix
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

@[expose] public def costs (A B : Matrix ι κ ℝ) : Set ℝ :=
  {t | ∃ x y,Nash A B x y ∧ t=min (rankCost x 1) (rankCost y 1)}
@[expose] public def cost (A B : Matrix ι κ ℝ) := sInf (costs A B)
@[expose] public def UniqueNash (A B : Matrix ι κ ℝ) : Prop :=
  ∃ x y, (∀ z w,Nash A B z w ↔ z=x ∧ w=y) ∧ (∀ i,0<x i) ∧ (∀ j,0<y j)
@[expose] public def special (A B : Matrix ι κ ℝ) : Prop :=
  UniqueNash A B ∧ ∃ i j k l,(A+B) i j≠(A+B) k l
/-- A game can contribute only via a genuine equilibrium. This deliberately
does not use any value assigned by Lean to an infimum of the empty set. -/
@[expose] public def eligible (u : Bool) {n : ℕ} (pair : Grid 1 n n × Grid 1 n n) : Prop :=
  let A := gridPayoff pair.1
  let B := gridPayoff pair.2
  (∃ x y,Nash A B x y) ∧ (u=true → special A B)
@[expose] public def family (u : Bool) (n : ℕ) : Finset (Grid 1 n n × Grid 1 n n) :=
  by classical exact Finset.univ.filter (eligible u)
@[expose] public def extremum (u : Bool) (n : ℕ) : ℝ :=
  if h : (family u n).Nonempty then (family u n).sup' h (fun p => cost (gridPayoff p.1) (gridPayoff p.2)) else 0

public theorem cost_le (A B : Matrix ι κ ℝ) {x y} (h : Nash A B x y) :
    cost A B ≤ min (rankCost x 1) (rankCost y 1) := by
  apply csInf_le (s:=costs A B) _ ⟨x,y,h,rfl⟩
  refine ⟨0,?_⟩; rintro _ ⟨z,w,_,rfl⟩; exact le_min (rankCost_nonneg ..) (rankCost_nonneg ..)

public theorem unique_cost (A B : Matrix ι κ ℝ) {x y} (h : ∀ z w,Nash A B z w ↔ z=x ∧ w=y) :
    cost A B=min (rankCost x 1) (rankCost y 1) := by
  have hc : costs A B={min (rankCost x 1) (rankCost y 1)} := by
    ext t; constructor
    · rintro ⟨z,w,hw,rfl⟩; obtain ⟨rfl,rfl⟩ := (h z w).mp hw; rfl
    · rintro rfl; exact ⟨x,y,(h x y).mpr ⟨rfl,rfl⟩,rfl⟩
  simp [cost,hc]

public theorem cost_le_extremum {n : ℕ} (u : Bool) (A B : Matrix (Fin n) (Fin n) ℝ)
    (ha : IsPayoffGrid 1 A) (hb : IsPayoffGrid 1 B) (he : ∃ x y,Nash A B x y)
    (hs : u=true → special A B) : cost A B ≤ extremum u n := by
  classical
  obtain ⟨a,rfl⟩ := exists_gridPayoff_eq ha; obtain ⟨b,rfl⟩ := exists_gridPayoff_eq hb
  have hm : (a,b)∈family u n := by
    unfold family
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(show eligible u (a,b) from ⟨he,hs⟩)⟩
  have hn : (family u n).Nonempty := ⟨(a,b),hm⟩
  simp only [extremum,dite_eq_left hn]; exact Finset.le_sup' (s:=family u n) (b:=(a,b)) (fun p : Grid 1 n n × Grid 1 n n => cost (gridPayoff p.1) (gridPayoff p.2)) hm

public theorem extremum_upper (u : Bool) (n : ℕ) : extremum u n ≤ Upper.heightBound 1 n := by
  classical
  unfold extremum
  split
  · apply Finset.sup'_le
    rintro ⟨a,b⟩ hm; have he : eligible u (a,b) := (Finset.mem_filter.mp hm).2
    obtain ⟨x,y,h⟩ := he.1
    obtain ⟨z,w,hz,_,_,dc,_⟩ := bounded_nash _ _ (gridPayoff_isPayoffGrid a) (gridPayoff_isPayoffGrid b) x y h
    exact (cost_le _ _ hz).trans ((min_le_left _ _).trans (by simpa using rankCost_le_clears dc 1))
  · unfold Upper.heightBound; positivity
end
end Patience.Bimatrix
