module
public import Patience.ProfileAmplification
public import Patience.TourLowerExtrema
public import Patience.EqualizerChainCast
public import Patience.OrdersProduct
import Mathlib.Data.Int.Order.Units

/-! # Concrete integer amplifier used as each coupled profile block -/
@[expose] public section
namespace Patience.Profile
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section

/-- Finite core of order r(r+1); the extremal inverse coordinate is chosen
only after proving the original input is a unimodular integer grid matrix. -/
theorem core_of_available {r q : ℕ} (hr : 4≤r) (hq : 0<q) (hav : Orders.Available r) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ) (a b : I),
      Fintype.card I=r*(r+1) ∧ IsUnit A ∧ (∀ i j,0≤A i j ∧ A i j≤(q:ℤ)) ∧
      (∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) ∧
      (((q:ℝ)*r/2)^(r*(r-1)-1))/(r:ℝ) ≤ (|A⁻¹ a b|:ℤ) := by
  classical
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨H,hg,hc,_,hs⟩ := hav.real_table
    let I := ((Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1))
    let P : Matrix I I ℝ := Tour.gridPinned H hg q
    choose g hg' using Tour.grid_bounded_natural H hg hc hs q hq
    let A : Matrix I I ℤ := of fun i j => ((g i j).val:ℤ)
    have hcast : Conversion.realMatrix A = P := by
      apply Matrix.ext; intro i j
      simpa [Conversion.realMatrix,A,P] using (hg' i j).symm
    have hd : |A.det|=1 := by
      have hd' := Tour.grid_abs_det H hg hc (q:ℝ)
      change |P.det|=1 at hd'; rw [←hcast] at hd'
      change |(A.map (fun z:ℤ => (z:ℝ))).det|=1 at hd'
      rw [← Int.cast_det] at hd'
      exact_mod_cast hd'
    have hu : IsUnit A := (isUnit_iff_isUnit_det A).mpr (Int.isUnit_iff_abs_eq.mpr hd)
    have hBi : P⁻¹ = Conversion.realMatrix A⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [←hcast,←Conversion.real_mul,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
        Conversion.real_one]
    obtain ⟨ab,_,hab⟩ := Finset.exists_max_image Finset.univ (fun p : I×I => |A⁻¹ p.1 p.2|) Finset.univ_nonempty
    obtain ⟨i,j,hij⟩ := Tour.grid_inverse_amplification H hg (by omega) hc hs (q:ℝ)
    change _ ≤ |P⁻¹ i j| at hij
    rw [hBi] at hij
    refine ⟨I,inferInstance,inferInstance,A,ab.1,ab.2,?_,hu,?_,?_,?_⟩
    · simp [I,Fintype.card_prod]; ring
    · intro i j
      change 0 ≤ ((g i j).val:ℤ) ∧ ((g i j).val:ℤ) ≤ q
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (g i j).isLt⟩
    · intro i j; exact hab (i,j) (Finset.mem_univ _)
    · simp only [Nat.add_sub_cancel] at hij ⊢
      apply hij.trans
      change |((A⁻¹ i j :ℤ):ℝ)| ≤ ((|A⁻¹ ab.1 ab.2|:ℤ):ℝ)
      exact_mod_cast hab (i,j) (Finset.mem_univ _)

theorem dyadic_order (R : ℕ) (hR : 0<R) :
    Orders.Available (2^Nat.log 2 R) ∧ 2^Nat.log 2 R ≤ R ∧ R < 2*(2^Nat.log 2 R) := by
  refine ⟨Orders.available_pow Orders.available_two _, Nat.pow_log_le_self 2 hR.ne', ?_⟩
  simpa [pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) R
end
end Patience.Profile
