module
public import Patience.ButsonMinorMomentFouvryRational

/-! Exact decomposition of the positive rational rows into actual
shifted dyadic shells. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem dyadic_shift_sum {V : Type*} [AddCommMonoid V] (B : ℕ) (f : ℕ → V) :
    (∑ m∈Ico B (B+B), f m) = ∑ r∈range B, f (r+B) := by
  refine sum_bij' (fun m _ => m-B) (fun r _ => r+B) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨ha,hb⟩ := mem_Ico.mp hm
    exact mem_range.mpr (by omega)
  · intro r hr
    have hh := mem_range.mp hr
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro m hm
    exact Nat.sub_add_cancel (mem_Ico.mp hm).1
  · intro r _
    exact Nat.add_sub_cancel r B
  · intro m hm
    rw [Nat.sub_add_cancel (mem_Ico.mp hm).1]

/-- The actual dyadic decomposition of consecutive positive rows,
with the rightmost completed shell filled only by actual zero terms. -/
theorem fouvryDyadic_sum {V : Type*} [AddCommMonoid V] (Z : ℕ)
    (f : ℕ → V) (hzero : ∀ m>Z, f m=0) :
    (∑ m∈Icc 1 Z, f m) =
      ∑ j∈range (Z.log2+1), ∑ r∈range (2^j), f (r+2^j) := by
  classical
  have hmap (m : ℕ) (hm : m∈Icc 1 Z) : m.log2∈range (Z.log2+1) := by
    obtain ⟨hm0,hmZ⟩ := mem_Icc.mp hm
    have hZ : Z≠0 := by omega
    have hh := (Nat.log2_eq_iff hZ).mp (rfl : Z.log2=Z.log2)
    exact mem_range.mpr ((Nat.log2_lt (by omega : m≠0)).mpr (hmZ.trans_lt hh.2))
  rw [←Finset.sum_fiberwise_of_maps_to hmap f]
  refine sum_congr rfl (fun j _ => ?_)
  rw [←dyadic_shift_sum (2^j) f]
  have hs : (Icc 1 Z).filter (fun m => m.log2=j) ⊆ Ico (2^j) (2^j+2^j) := by
    intro m hm
    obtain ⟨hm0,hh⟩ := mem_filter.mp hm
    have hmp := (mem_Icc.mp hm0).1
    have hbb := (Nat.log2_eq_iff (by omega : m≠0)).mp hh
    rw [pow_succ,mul_two] at hbb
    exact mem_Ico.mpr hbb
  apply sum_subset hs
  intro m hm hn
  apply hzero
  by_contra! hZ
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hm
  have hp : 0<(2:ℕ)^j := by positivity
  apply hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.trans_le hlo,hZ⟩,
    (Nat.log2_eq_iff (by omega : m≠0)).mpr ⟨hlo,by simpa [pow_succ,mul_two] using hhi⟩⟩

/-- The exact full positive row sum reindexes into actual rational
shells with the genuine dyadic endpoints and true right cutoff. -/
theorem fouvryRationalShell_dyadic_sum (X p a q : ℕ) (y T : ℝ) :
    (∑ m∈Icc 1 ⌊T⌋₊, ‖∑ h∈range (fouvryShellLength X p y T m),
      fouvryShellCoeff X p y h * smoothCircleChar (((m*p*h:ℕ):ℝ)*(a:ℝ)/(q:ℝ))‖) =
      ∑ j∈range ((⌊T⌋₊:ℕ).log2+1), fouvryRationalShell X p (2^j) (2^j) a q y T := by
  unfold fouvryRationalShell
  apply fouvryDyadic_sum
  intro m hm
  have hmt : T<(m:ℝ) := lt_of_not_ge (fun h => (not_le_of_gt hm) (Nat.le_floor h))
  rw [fouvryShellLength]
  have he : ¬ (m∈friables X y ∧ (m:ℝ)≤T ∧ T<((m*p:ℕ):ℝ) ∧ m.maxPrimeFac≤p) :=
    fun h => (not_le_of_gt hmt) h.2.1
  simp only [ite_eq_right he,range_zero,sum_empty,norm_zero]

/-- Dyadic shells below the source first-crossing range have no
rows at all, rather than incurring an artificial Davenport cost. -/
theorem fouvryRationalShell_zero_of_below (X p B a q : ℕ) (y T : ℝ)
    (hT : ((2*B*p:ℕ):ℝ)≤T) :
    fouvryRationalShell X p B B a q y T=0 := by
  unfold fouvryRationalShell
  refine sum_eq_zero (fun m hm => ?_)
  have hmp : (m+B)*p≤2*B*p :=
    Nat.mul_le_mul_right p (by have h := mem_range.mp hm; omega)
  have hmp' : (↑((m+B)*p):ℝ)≤T := (by exact_mod_cast hmp : (↑((m+B)*p):ℝ)≤↑(2*B*p)).trans hT
  unfold fouvryShellLength
  have he : ¬ (m+B∈friables X y ∧ (m+B:ℕ)≤T ∧ T<((m+B)*p:ℕ) ∧ (m+B).maxPrimeFac≤p) :=
    fun h => (not_lt_of_ge hmp') h.2.2.1
  simp only [ite_eq_right he,range_zero,sum_empty,norm_zero]

end
end Patience.Sharp
