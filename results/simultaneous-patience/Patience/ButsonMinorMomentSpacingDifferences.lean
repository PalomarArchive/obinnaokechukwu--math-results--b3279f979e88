module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Counting difference frequencies in a finite Fejér polynomial. -/

@[expose] public section
namespace Patience.Sharp
open Finset

private theorem sum_lower_triangle (f : ℕ → ℝ) (N j : ℕ) (hj : j<N)
    (hf : ∀ d, 0≤f d) :
    (∑ k∈(range N).filter (fun k => k≤j), f (j-k)) ≤ ∑ d∈range N, f d := by
  have hinj : Set.InjOn (fun k : ℕ => j-k) ↑((range N).filter (fun k => k≤j)) := by
    intro a ha b hb h
    change j-a=j-b at h
    have ha' := (mem_filter.mp (show a∈(range N).filter (fun k => k≤j) from ha)).2
    have hb' := (mem_filter.mp (show b∈(range N).filter (fun k => k≤j) from hb)).2
    omega
  rw [←Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf d)
  intro d hd
  obtain ⟨k,_,rfl⟩ := mem_image.mp hd
  exact mem_range.mpr ((Nat.sub_le _ _).trans_lt hj)

private theorem sum_upper_triangle (f : ℕ → ℝ) (N j : ℕ)
    (hf : ∀ d, 0≤f d) :
    (∑ k∈(range N).filter (fun k => ¬k≤j), f (k-j)) ≤ ∑ d∈Ico 1 N, f d := by
  have hinj : Set.InjOn (fun k : ℕ => k-j) ↑((range N).filter (fun k => ¬k≤j)) := by
    intro a ha b hb h
    change a-j=b-j at h
    have ha' := (mem_filter.mp (show a∈(range N).filter (fun k => ¬k≤j) from ha)).2
    have hb' := (mem_filter.mp (show b∈(range N).filter (fun k => ¬k≤j) from hb)).2
    omega
  rw [←Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf d)
  intro d hd
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
  obtain ⟨hk,hh⟩ := mem_filter.mp hk
  have hkr := mem_range.mp hk
  exact mem_Ico.mpr ⟨by omega,by omega⟩

/-- The diagonal frequency is counted once per row. Each strictly
positive difference index contributes at most twice per row. -/
theorem momentFejer_differences_count {N : ℕ} (hN : 0<N) {f : ℕ → ℝ}
    (hf : ∀ d, 0≤f d) :
    (∑ j∈range N, ∑ k∈range N, f ((j:ℤ)-k).natAbs) ≤
      (N:ℝ)*(f 0 + 2*∑ d∈Ico 1 N, f d) := by
  classical
  have hr : range N = insert 0 (Ico 1 N) := by
    ext x
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  have hz : 0∉Ico 1 N := by simp
  have hrow : ∀ j∈range N,
      (∑ k∈range N, f ((j:ℤ)-k).natAbs) ≤ f 0 + 2*∑ d∈Ico 1 N, f d := by
    intro j hj
    rw [←Finset.sum_filter_add_sum_filter_not (s:=range N) (p := fun k => k≤j)]
    have hl (k : ℕ) (hk : k∈(range N).filter (fun k => k≤j)) :
        ((j:ℤ)-k).natAbs=j-k := by
      have hh := (mem_filter.mp hk).2
      rw [←Int.ofNat_sub hh,Int.natAbs_natCast]
    have hu (k : ℕ) (hk : k∈(range N).filter (fun k => ¬k≤j)) :
        ((j:ℤ)-k).natAbs=k-j := by
      have hh := (mem_filter.mp hk).2
      rw [←Int.natAbs_neg,neg_sub,←Int.ofNat_sub (by omega),Int.natAbs_natCast]
    rw [sum_congr rfl (fun k hk => congrArg f (hl k hk)),
      sum_congr rfl (fun k hk => congrArg f (hu k hk))]
    have hleft := sum_lower_triangle f N j (mem_range.mp hj) hf
    have hright := sum_upper_triangle f N j hf
    have he : (∑ d∈range N, f d) = f 0 + ∑ d∈Ico 1 N, f d := by rw [hr,Finset.sum_insert hz]
    rw [he] at hleft
    linarith
  calc
    _ ≤ ∑ _j∈range N, (f 0 + 2*∑ d∈Ico 1 N, f d) := Finset.sum_le_sum hrow
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]

end Patience.Sharp
