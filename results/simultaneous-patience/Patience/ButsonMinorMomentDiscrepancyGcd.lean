module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat

/-! The exact gcd grouping of positive harmonic indices used directly
after the Erdős–Turán upper count in Harper §4. -/

@[expose] public section
namespace Patience.Sharp
open Finset

/-- The prescribed harmonic index is uniquely decomposed as h·j'
with h dividing q and j' coprime to q/h. This identity permits any
actual weight at that index, including Harper's wave divided by j. -/
theorem momentHarmonics_gcd_sum {V : Type*} [AddCommMonoid V] (J q : ℕ)
    (hq : 0<q) (f : ℕ → V) :
    (∑ j∈Icc 1 J, f j) =
      ∑ h∈q.divisors, ∑ k∈(Icc 1 (J/h)).filter (fun k => k.Coprime (q/h)), f (k*h) := by
  classical
  have hmap : ∀ j∈Icc 1 J, j.gcd q∈q.divisors := fun j _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right j q,hq.ne'⟩
  rw [←Finset.sum_fiberwise_of_maps_to hmap f]
  refine sum_congr rfl (fun h hh => ?_)
  have hd := (Nat.mem_divisors.mp hh).1
  have hpos := Nat.pos_of_dvd_of_pos hd hq
  let U := (Icc 1 J).filter (fun j => j.gcd q=h)
  let W := (Icc 1 (J/h)).filter (fun k => k.Coprime (q/h))
  have he : ∀ j∈U, j/h∈W := by
    intro j hj
    obtain ⟨hj1,hg⟩ := mem_filter.mp hj
    obtain ⟨hja,hjb⟩ := mem_Icc.mp hj1
    have hjd : h∣j := hg ▸ Nat.gcd_dvd_left j q
    have hjq : j/h>0 := Nat.div_pos (Nat.le_of_dvd hja hjd) hpos
    have hcop : (j/h).Coprime (q/h) := by
      rw [← hg]
      exact Nat.coprime_div_gcd_div_gcd (by simpa only [hg] using hpos)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hjq,Nat.div_le_div_right hjb⟩,hcop⟩
  have hu : ∀ k∈W, k*h∈U := by
    intro k hk
    obtain ⟨hk1,hcp⟩ := mem_filter.mp hk
    obtain ⟨hka,hkb⟩ := mem_Icc.mp hk1
    have hle : k*h≤J := (Nat.le_div_iff_mul_le hpos).mp hkb
    have hg : (k*h).gcd q=h := by
      conv_lhs => rw [← Nat.div_mul_cancel hd]
      rw [Nat.gcd_mul_right, hcp.gcd_eq_one, one_mul]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hka hpos,hle⟩,hg⟩
  refine Finset.sum_bij' (fun j _ => j/h) (fun k _ => k*h) he hu ?_ ?_ ?_
  · intro j hj
    have hg := (mem_filter.mp hj).2
    exact Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left j q)
  · intro k _
    exact Nat.mul_div_cancel k hpos
  · intro j hj
    have hg := (mem_filter.mp hj).2
    rw [Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left j q)]

end Patience.Sharp
