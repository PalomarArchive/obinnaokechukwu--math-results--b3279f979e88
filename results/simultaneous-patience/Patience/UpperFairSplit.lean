module
public import Patience.UpperFairSynthesis
public import Patience.UpperFairGrid

/-! # A concrete middle-cut split of the fixed Euler walk

If a half misses a group, we fill just its constant Hadamard direction.
No group is missed by both halves. Thus this implementation does not need
a specially chosen Euler permutation in which every half visits every group. -/
open Matrix Finset Patience.Tour
open scoped Matrix BigOperators
namespace Patience.Fair
variable {k : ℕ}
@[expose] public def early (l : Fin (length k)) := univ.filter fun t => t≤l
@[expose] public def late (j : Fin (length k)) := univ.filter fun t => j≤t

public theorem fills_disjoint (hk : 2≤k) (l j : Fin (length k)) (hadj : l.val+1=j.val) :
    halfFill (early l) ⬝ᵥ halfFill (late j)=0 := by
  apply Finset.sum_eq_zero
  intro g _
  let t := visit hk g
  have ht : grp k t=g := visit_grp hk g
  by_cases hl : t≤l
  · have he : (halfTimes (early l) g).Nonempty := ⟨t,by simp [halfTimes,early,ht,hl]⟩
    simp [halfFill,he]
  · have hj : j≤t := by omega
    have he : (halfTimes (late j) g).Nonempty := ⟨t,by simp [halfTimes,late,ht,hj]⟩
    simp [halfFill,he]

variable (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)
variable (hc : ∀ i,H i 0=1) (hs : ∀ i j,H i j=1 ∨ H i j= -1)

include hc hs in
public theorem middle_nonzero (b : ℝ) (hb : 2≤b) (l j : Fin (length k)) (p : Point k) :
    physicalVec H hg ((Tour.resolvent (length k) b).row l) (halfFill (early l)) p ≠ 0 ∧
    physicalVec H hg ((Tour.resolvent (length k) b).col j) (halfFill (late j)) p ≠ 0 := by
  constructor
  · have he : Set.InjOn (fun t : Fin (length k) => l.val-t.val) (early l) := by
      intro a ha b hb h; have h1 : a≤l := by simpa [early] using ha
      have h2 : b≤l := by simpa [early] using hb
      exact Fin.ext (by dsimp at h; omega)
    have hrow : (Tour.resolvent (length k) b).row l = fun i => if i∈early l then b^(l.val-i.val) else 0 := by
      funext t; simp only [row,early,resolvent_apply,mem_filter,mem_univ,true_and,Fin.le_def]
    rw [hrow]; exact physical_ne_zero H hg hc hs _ _ he b hb _
  · have he : Set.InjOn (fun t : Fin (length k) => t.val-j.val) (late j) := by
      intro a ha b hb h; have h1 : j≤a := by simpa [late] using ha
      have h2 : j≤b := by simpa [late] using hb
      exact Fin.ext (by dsimp at h; omega)
    have hcol : (Tour.resolvent (length k) b).col j = fun i => if i∈late j then b^(i.val-j.val) else 0 := by
      funext t; simp only [Matrix.col,transpose_apply,late,resolvent_apply,mem_filter,mem_univ,true_and,Fin.le_def]
    rw [hcol]; exact physical_ne_zero H hg hc hs _ _ he b hb _

include hc in
public theorem middle_backward (b : ℝ) (l : Fin (length k)) (z : Fin (k+1) → ℝ) :
    physicalVec H hg ((Tour.resolvent (length k) b).row l) z ᵥ* (gridFrame H hg).main b 1 =
      (gridFrame H hg).U.col l + (gridFrame H hg).E *ᵥ z := by
  rw [←dual_physical H hg hc,fair_backward]
  have h := dual_physical H hg hc (Pi.single l 1) z
  rwa [single_one_vecMul,physicalVec,mulVec_single_one] at h

@[expose] public noncomputable def middleCore (hk : 2≤k) {q : ℕ} (hq : 0<q)
    (l j : Fin (length k)) (hadj : l.val+1=j.val) : SplitCore (Point k) q :=
  let b := (q:ℝ)*((k+1:ℕ):ℝ)
  have hb : 2≤b := by
    have h1 : (1:ℝ)≤q := by exact_mod_cast hq
    have h2 : (2:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2≤k+1)
    exact h2.trans (by simpa [b] using (mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ)≤(k+1:ℕ))))
  { A := (gridFrame H hg).main b 1
    unit := frame_main_unit _ _
    grid := unpinned_grid H hg hs hq
    x := physicalVec H hg ((Tour.resolvent (length k) b).row l) (halfFill (early l))
    y := physicalVec H hg ((Tour.resolvent (length k) b).col j) (halfFill (late j))
    xnz := fun p => (middle_nonzero H hg hc hs b hb l j p).1
    ynz := fun p => (middle_nonzero H hg hc hs b hb l j p).2
    cgrid := fun p => by
      rw [physicalVec,fair_forward]
      exact physical_target H hg hc hs (late j) j (by simp [late]) p
    dgrid := fun p => by
      rw [middle_backward H hg hc]
      exact physical_target H hg hc hs (early l) l (by simp [early]) p
    cut := by
      rw [←dual_physical H hg hc, fair_backward]
      exact fair_cut _ _ _ _ _ (by omega) _ _ (fills_disjoint hk l j hadj) }

public theorem middle_mass (hk : 2≤k) {q : ℕ} (hq : 0<q) (l j : Fin (length k))
    (hadj : l.val+1=j.val) :
    let S := middleCore H hg hc hs hk hq l j hadj
    let b := (q:ℝ)*((k+1:ℕ):ℝ)
    b^l.val ≤ ∑ i,|S.x i| ∧ b^(length k-1-j.val) ≤ ∑ i,|S.y i| := by
  intro S b
  have hlen : 0<length k := by rw [length_eq]; positivity
  let t : Fin (length k) := ⟨0,hlen⟩
  let u : Fin (length k) := ⟨length k-1,by omega⟩
  constructor
  · have h := physical_lower H hg hs ((Tour.resolvent (length k) b).row l) (halfFill (early l)) t
    change b^l.val ≤ ∑ i,|physicalVec H hg ((Tour.resolvent (length k) b).row l) (halfFill (early l)) i|
    simpa only [Matrix.row,resolvent_apply,t,Nat.zero_le,ite_true,Nat.sub_zero,abs_of_nonneg (pow_nonneg (by positivity : 0≤b) _)] using h
  · have h := physical_lower H hg hs ((Tour.resolvent (length k) b).col j) (halfFill (late j)) u
    have hju : j.val≤u.val := by dsimp [u]; omega
    change b^(length k-1-j.val) ≤ ∑ i,|physicalVec H hg ((Tour.resolvent (length k) b).col j) (halfFill (late j)) i|
    simpa only [Matrix.col,transpose_apply,resolvent_apply,ite_eq_left hju,abs_of_nonneg (pow_nonneg (by positivity : 0≤b) _)] using h
end Patience.Fair
