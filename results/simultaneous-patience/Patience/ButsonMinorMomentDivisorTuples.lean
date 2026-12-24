module
public import Patience.ButsonMinorMomentDivisorBound
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Finite counting for the truncated-divisor moment in Bourgain's
large-values argument; cf. Henriot–Hughes Proposition 4.8. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Positive divisors not exceeding the cutoff (encoded as d minus one). -/
def momentDivisors (Q n : ℕ) : Finset (Fin Q) :=
  univ.filter (fun d => d.val+1 ∣ n)

/-- LCM of the actual divisors encoded by a tuple. -/
def momentDivisorLcm {B Q : ℕ} (u : Fin B → Fin Q) : ℕ :=
  univ.lcm (fun j => (u j).val+1)

private theorem momentDivisorLcm_pos {B Q : ℕ} (u : Fin B → Fin Q) :
    0<momentDivisorLcm u :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)

private theorem momentDivisorLcm_le {B Q : ℕ} (u : Fin B → Fin Q) :
    momentDivisorLcm u ≤ Q^B := by
  have hpos : 0 < ∏ j : Fin B, ((u j).val+1) := by positivity
  refine (Nat.le_of_dvd hpos (Finset.lcm_dvd ?_)).trans ?_
  · exact fun j hj => Finset.dvd_prod_of_mem _ hj
  · simpa using
      (Finset.prod_le_prod (s:=univ) (fun j _ => Nat.succ_le_of_lt (u j).isLt :
        ∀ j : Fin B, j∈univ → (u j).val+1 ≤ Q))

private theorem filtered_tuples_card (B Q n : ℕ) :
    ((univ : Finset (Fin B → Fin Q)).filter (fun u => momentDivisorLcm u ∣ n)).card =
      (momentDivisors Q n).card^B := by
  classical
  let S := (univ : Finset (Fin B → Fin Q)).filter (fun u => momentDivisorLcm u ∣ n)
  let e : S ≃ (Fin B → momentDivisors Q n) :=
    { toFun := fun u j => ⟨u.val j, mem_filter.mpr ⟨mem_univ _, Finset.lcm_dvd_iff.mp
          ((mem_filter.mp u.property).2) j (mem_univ _)⟩⟩
      invFun := fun u => ⟨fun j => (u j).val, mem_filter.mpr ⟨mem_univ _, Finset.lcm_dvd
          (fun j _ => (mem_filter.mp (u j).property).2)⟩⟩
      left_inv := fun u => Subtype.ext (funext (fun _ => rfl))
      right_inv := fun u => funext (fun _ => Subtype.ext rfl) }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e

private theorem lcm_fiber_card_le {B Q l : ℕ} (hl : 0<l) :
    ((univ : Finset (Fin B → Fin Q)).filter (fun u => momentDivisorLcm u=l)).card ≤
      l.divisors.card^B := by
  classical
  let S := (univ : Finset (Fin B → Fin Q)).filter (fun u => momentDivisorLcm u=l)
  let f (u : S) (j : Fin B) : l.divisors := ⟨(u.val j).val+1, by
    rw [Nat.mem_divisors]
    refine ⟨?_,hl.ne'⟩
    rw [← (mem_filter.mp u.property).2]
    exact Finset.dvd_lcm (f:=fun j => (u.val j).val+1) (mem_univ j)⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact Nat.succ.inj (congrArg Subtype.val (congrFun h j))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

private theorem multiples_card_le (X : ℕ) {l : ℕ} (hl : 0<l) :
    ((Icc 1 X).filter (l ∣ ·)).card ≤ X/l := by
  let S := (Icc 1 X).filter (l ∣ ·)
  let f (n : S) : Fin (X/l) :=
    ⟨n.val/l-1, by
      have hn := mem_Icc.mp (mem_filter.mp n.property).1
      have hp := Nat.div_pos (Nat.le_of_dvd (by omega) (mem_filter.mp n.property).2) hl
      have hle := Nat.div_le_div_right hn.2 (c:=l)
      omega⟩
  have hf : Function.Injective f := by
    intro u v h
    have hq : u.val/l-1=v.val/l-1 := congrArg Fin.val h
    have hu := Nat.div_mul_cancel (mem_filter.mp u.property).2
    have hv := Nat.div_mul_cancel (mem_filter.mp v.property).2
    have hpu := Nat.div_pos (Nat.le_of_dvd (by have := (mem_Icc.mp (mem_filter.mp u.property).1).1; omega)
      (mem_filter.mp u.property).2) hl
    have hpv := Nat.div_pos (Nat.le_of_dvd (by have := (mem_Icc.mp (mem_filter.mp v.property).1).1; omega)
      (mem_filter.mp v.property).2) hl
    have he : u.val/l=v.val/l := by omega
    apply Subtype.ext
    rw [←hu,←hv,he]
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Exact finite grouping majorant for the actual truncated divisor moments.
Only positive frequencies are included. -/
theorem momentDivisors_power_sum_le (B Q X : ℕ) :
    (∑ n ∈ Icc 1 X, (momentDivisors Q n).card^B) ≤
      ∑ l ∈ Icc 1 (Q^B), l.divisors.card^B * (X/l) := by
  classical
  simp_rw [←filtered_tuples_card, Finset.card_filter]
  rw [Finset.sum_comm]
  let g (u : Fin B → Fin Q) := ∑ n∈Icc 1 X, if momentDivisorLcm u ∣ n then 1 else 0
  have hm : ∀ u ∈ (univ : Finset (Fin B → Fin Q)), momentDivisorLcm u ∈ Icc 1 (Q^B) :=
    fun u _ => mem_Icc.mpr ⟨momentDivisorLcm_pos u, momentDivisorLcm_le u⟩
  change (∑ u, g u) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hm g]
  refine Finset.sum_le_sum (fun l hl => ?_)
  have h0 : 0<l := (mem_Icc.mp hl).1
  have he : (∑ u ∈ (univ : Finset (Fin B → Fin Q)).filter (fun u => momentDivisorLcm u=l), g u) =
      ((univ : Finset (Fin B → Fin Q)).filter (fun u => momentDivisorLcm u=l)).card *
        ((Icc 1 X).filter (l ∣ ·)).card := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun u hu => by
      simp only [g, (mem_filter.mp hu).2]
      exact (Finset.card_filter _ _).symm)
  rw [he]
  exact Nat.mul_le_mul (lcm_fiber_card_le h0) (multiples_card_le X h0)

end
end Patience.Sharp
