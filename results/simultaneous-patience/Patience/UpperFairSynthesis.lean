module
public import Patience.UpperFairPowers
public import Patience.TourForward

/-! # Pointwise nonvanishing and mass of a signed split solution -/
open Matrix Finset Patience.Tour
open scoped Matrix BigOperators
namespace Patience.Fair
variable {k : ℕ}
public abbrev Point (k : ℕ) := Fin (k+1) × Fin (k+1)

@[expose] public noncomputable def halfTimes (T : Finset (Fin (length k))) (g : Fin (k+1)) :=
  T.filter fun t => grp k t=g

@[expose] public noncomputable def halfFill (T : Finset (Fin (length k))) (g : Fin (k+1)) : ℝ :=
  if (halfTimes T g).Nonempty then 0 else 1

variable (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)

@[expose] public noncomputable def physicalVec (a : Fin (length k) → ℝ) (z : Fin (k+1)→ℝ) :
    Point k → ℝ := (gridFrame H hg).U *ᵥ a + (gridFrame H hg).E *ᵥ z

public theorem dual_physical (hc : ∀ i,H i 0=1) (a : Fin (length k) → ℝ) (z : Fin (k+1)→ℝ) :
    (((k+1:ℕ):ℝ)) • (a ᵥ* (gridFrame H hg).V + z ᵥ* (gridFrame H hg).L) =
      physicalVec H hg a z := by
  funext p
  have hn : (((k+1:ℕ):ℝ))≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,physicalVec,vecMul,mulVec,dotProduct,mul_add,mul_sum,grid_V,grid_U,grid_L H hg hc,grid_E H hg hc]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · by_cases h : grp k i=p.2
    · rw [ite_eq_left h,ite_eq_left h.symm]; field_simp
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; ring
  · by_cases h : i=p.2
    · rw [ite_eq_left h,ite_eq_left h.symm]; field_simp
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; ring

public theorem physical_read (a : Fin (length k) → ℝ) (z : Fin (k+1) → ℝ) :
    (gridFrame H hg).V *ᵥ physicalVec H hg a z = a := by
  rw [physicalVec,mulVec_add,mulVec_mulVec,(gridFrame H hg).vu,one_mulVec,
    mulVec_mulVec,(gridFrame H hg).ve,zero_mulVec,add_zero]

public theorem physical_lower (hs : ∀ i j,H i j=1 ∨ H i j= -1)
    (a : Fin (length k) → ℝ) (z : Fin (k+1) → ℝ) (t : Fin (length k)) :
    |a t| ≤ ∑ i, |physicalVec H hg a z i| := by
  have hv (p : Point k) : |(gridFrame H hg).V t p| ≤ 1 := by
    rw [grid_V]; split
    · rcases hs p.1 (col k t) with h|h <;> simp [h,abs_inv,abs_of_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1)] <;>
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 k)
    · simp
  have h := congrFun (physical_read H hg a z) t
  rw [←h]
  change |∑ p, (gridFrame H hg).V t p * physicalVec H hg a z p| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hv p)

public theorem physical_ne_zero (hc : ∀ i,H i 0=1) (hs : ∀ i j,H i j=1 ∨ H i j= -1)
    (T : Finset (Fin (length k))) (e : Fin (length k) → ℕ) (he : Set.InjOn e T)
    (b : ℝ) (hb : 2≤b) (p : Point k) :
    physicalVec H hg (fun i => if i∈T then b^e i else 0) (halfFill T) p ≠ 0 := by
  classical
  have hsum : ((gridFrame H hg).U *ᵥ (fun i => if i∈T then b^e i else 0)) p =
      ∑ i ∈ halfTimes T p.2,H p.1 (col k i)*b^e i := by
    unfold halfTimes
    rw [Finset.sum_filter,←Finset.sum_ite_mem_eq]
    unfold mulVec dotProduct
    apply sum_congr rfl
    intro i _
    dsimp only; rw [grid_U H hg p i]
    by_cases h : p.2=grp k i
    · rw [ite_eq_left h]; by_cases hm : i∈T <;> simp [hm,h.symm]
    · rw [ite_eq_right h]; by_cases hm : i∈T <;> simp [hm,Ne.symm h]
  change _ + ((gridFrame H hg).E *ᵥ (halfFill T)) p ≠ 0
  rw [hsum,constants_copy H hg hc]
  by_cases h : (halfTimes T p.2).Nonempty
  · rw [halfFill,ite_eq_left h,add_zero]
    apply signed_powers_ne_zero _ h _ (he.mono (filter_subset _ _)) _ _ b hb
    intro i _; rcases hs p.1 (col k i) with h|h <;> simp [h]
  · simp [halfFill,Finset.not_nonempty_iff_eq_empty.mp h]

public theorem physical_target (hc : ∀ i,H i 0=1) (hs : ∀ i j,H i j=1 ∨ H i j= -1)
    (T : Finset (Fin (length k))) (j : Fin (length k)) (hj : j∈T) (p : Point k) :
    let v := ((gridFrame H hg).U.col j + (gridFrame H hg).E *ᵥ halfFill T) p
    v=0 ∨ v=1 ∨ v= -1 := by
  change (fun v : ℝ => v=0 ∨ v=1 ∨ v= -1) ((gridFrame H hg).U p j + ((gridFrame H hg).E *ᵥ halfFill T) p)
  rw [grid_U,constants_copy H hg hc]
  by_cases h : p.2=grp k j
  · have he : (halfTimes T p.2).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,h.symm⟩⟩
    dsimp only; rw [ite_eq_left h,halfFill,ite_eq_left he,add_zero]
    exact Or.inr (hs _ _)
  · dsimp only; rw [ite_eq_right h,zero_add,halfFill]; split <;> simp

end Patience.Fair
