module
public import Patience.TourGrid
public import Patience.UpperFairFrame

/-! # The unpinned physical split game has signed entries in the q-grid -/
open Matrix Finset Patience.Tour
open scoped Matrix BigOperators
namespace Patience.Fair
variable {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
variable (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)

private theorem shift_entry {s : ℕ} {I J : Type*} (A : Matrix I (Fin s) ℝ)
    (B : Matrix (Fin s) J ℝ) (b : ℝ) (i : I) (j : J) :
    (A * band s b 1 * B) i j =
      ∑ z : Fin s × Fin s, if (z.2 : ℕ) = (z.1 : ℕ)+1
        then b * A i z.2 * B z.1 j else 0 := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,band_apply,pow_one,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> ring

public theorem unpinned_entry (q : ℝ) (x y : Fin (k+1) × Fin (k+1)) :
    ((gridFrame H hg).main (q*((k+1:ℕ):ℝ)) 1) x y = (1 : Matrix _ _ ℝ) x y -
      ∑ z : Fin (length k) × Fin (length k), if fires x.2 y.2 z then
          q*H x.1 (col k z.2)*H y.1 (col k z.1) else 0 := by
  simp only [Frame.main,sub_self,Matrix.mul_zero,Matrix.zero_mul,add_zero,Matrix.sub_apply,shift_entry]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [grid_U,grid_V]
  have hr : (((k+1:ℕ):ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  unfold fires
  split_ifs <;> simp_all; field_simp

public theorem unpinned_grid (hs : ∀ i j, H i j=1 ∨ H i j= -1) {q : ℕ} (hq : 0<q)
    (x y : Fin (k+1) × Fin (k+1)) :
    ∃ z : ℤ, ((gridFrame H hg).main ((q:ℝ)*((k+1:ℕ):ℝ)) 1) x y=z ∧ |z|≤q := by
  classical
  rw [unpinned_entry]
  by_cases hz : ∃ z, fires x.2 y.2 z
  · obtain ⟨z,hz⟩ := hz
    have hxy : x ≠ y := fun h => fires_ne hz (congrArg Prod.snd h)
    rw [Matrix.one_apply_ne hxy,zero_sub,Finset.sum_eq_single z,ite_eq_left hz]
    · rcases hs x.1 (col k z.2) with h|h <;> rcases hs y.1 (col k z.1) with h'|h' <;>
        rw [h,h']
      · exact ⟨-(q:ℤ),by simp,by simp⟩
      · exact ⟨q,by simp,by simp⟩
      · exact ⟨q,by simp,by simp⟩
      · exact ⟨-(q:ℤ),by simp,by simp⟩
    · intro w _ hw
      exact ite_eq_right (fun hf => hw (fires_unique hf hz))
    · simp
  · simp only [not_exists.mp hz,ite_false,Finset.sum_const_zero,sub_zero,Matrix.one_apply]
    split
    · exact ⟨1,by simp,by simpa using (show (1:ℤ)≤q by exact_mod_cast hq)⟩
    · exact ⟨0,by simp,by simp⟩
end Patience.Fair
