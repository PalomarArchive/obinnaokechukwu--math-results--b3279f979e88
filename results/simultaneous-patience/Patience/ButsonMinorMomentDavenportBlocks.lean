module
public import Patience.ButsonMinorMomentDavenportParseval
public import Mathlib.Algebra.Order.Chebyshev

/-! The rational bilinear L² bound from complete residue blocks; the
rows and columns are actual consecutive integer intervals. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem residue_fiber_card_le {q : ℕ} [NeZero q] (H : ℕ) (a : ZMod q) :
    ((range H).filter (fun h : ℕ => (h:ZMod q)=a)).card ≤ H/q+1 := by
  let S := (range H).filter (fun h : ℕ => (h:ZMod q)=a)
  let F (h : S) : Fin (H/q+1) :=
    ⟨h.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp h.property).1).le)⟩
  have hi : Function.Injective F := by
    intro u v h
    have hdiv : u.val/q=v.val/q := congrArg Fin.val h
    have hmod : u.val%q=v.val%q := by
      have he := (mem_filter.mp u.property).2.trans (mem_filter.mp v.property).2.symm
      rwa [ZMod.natCast_eq_natCast_iff'] at he
    apply Subtype.ext
    calc
      u.val = u.val%q+q*(u.val/q) := (Nat.mod_add_div _ _).symm
      _ = v.val%q+q*(v.val/q) := by rw [hmod,hdiv]
      _ = v.val := Nat.mod_add_div _ _
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective F hi

private theorem residue_group_energy {q : ℕ} [NeZero q] (H : ℕ) (b : ℕ → ℂ) :
    (∑ a : ZMod q, ‖∑ h∈(range H).filter (fun h : ℕ => (h:ZMod q)=a), b h‖^2) ≤
      ((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖b h‖^2) := by
  rw [←Finset.sum_fiberwise_of_maps_to (fun h (_:h∈range H) => mem_univ (h:ZMod q))
    (fun h => ‖b h‖^2),Finset.mul_sum]
  refine sum_le_sum (fun a _ => ?_)
  let S := (range H).filter (fun h : ℕ => (h:ZMod q)=a)
  change ‖∑ h∈S, b h‖^2 ≤ ((H/q+1:ℕ):ℝ)*(∑ h∈S, ‖b h‖^2)
  calc
    _ ≤ (∑ h∈S, ‖b h‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (S.card:ℝ)*(∑ h∈S, ‖b h‖^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast residue_fiber_card_le H a)
      (sum_nonneg (fun _ _ => sq_nonneg _))

/-- The exact rational wave at consecutive integer arguments, with
arbitrary complex coefficients on a consecutive interval. -/
def davenportBlockWave {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (H : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ h∈range H, b h * ZMod.stdAddChar ((m:ZMod q)*u.val*(h:ZMod q))

private theorem davenportBlockWave_eq_residues {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (H : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    davenportBlockWave u H b m =
      davenportResidueWave u (fun a => ∑ h∈(range H).filter (fun h : ℕ => (h:ZMod q)=a), b h)
        (m:ZMod q) := by
  rw [davenportBlockWave,davenportResidueWave,←Finset.sum_fiberwise_of_maps_to
    (fun h (_:h∈range H) => mem_univ (h:ZMod q))]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_mul]
  refine sum_congr rfl (fun h hh => ?_)
  rw [(mem_filter.mp hh).2]

/-- Exact residue multiplicity version of the Davenport rational
bilinear L² bound, with no coefficient size hypothesis. -/
theorem davenportBlockWave_energy_le {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (M H : ℕ) (b : ℕ → ℂ) :
    (∑ m∈range M, ‖davenportBlockWave u H b m‖^2) ≤
      ((M/q+1:ℕ):ℝ)*q*((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖b h‖^2) := by
  let c (a : ZMod q) := ∑ h∈(range H).filter (fun h : ℕ => (h:ZMod q)=a), b h
  have hm :
      (∑ m∈range M, ‖davenportBlockWave u H b m‖^2) ≤
        ((M/q+1:ℕ):ℝ)*(∑ a : ZMod q, ‖davenportResidueWave u c a‖^2) := by
    simp only [davenportBlockWave_eq_residues]
    change (∑ m∈range M, ‖davenportResidueWave u c (m:ZMod q)‖^2) ≤ _
    rw [←Finset.sum_fiberwise_of_maps_to (fun m (_:m∈range M) => mem_univ (m:ZMod q)),
      Finset.mul_sum]
    refine sum_le_sum (fun a _ => ?_)
    have hfix :
        (∑ m∈(range M).filter (fun m : ℕ => (m:ZMod q)=a), ‖davenportResidueWave u c (m:ZMod q)‖^2) =
          (((range M).filter (fun m : ℕ => (m:ZMod q)=a)).card:ℝ)*‖davenportResidueWave u c a‖^2 := by
      rw [← nsmul_eq_mul,←Finset.sum_const]
      refine sum_congr rfl (fun m hm => ?_)
      rw [(mem_filter.mp hm).2]
    rw [hfix]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast residue_fiber_card_le M a) (sq_nonneg _)
  refine hm.trans ?_
  rw [davenportResidueWave_parseval]
  calc
    _ ≤ ((M/q+1:ℕ):ℝ)*q*(((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖b h‖^2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (residue_group_energy H b)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

end
end Patience.Sharp
