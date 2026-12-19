module

public import UniqueSums.BudgetSufficiency
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Why a height-independent profile must be a summable sequence
The zero-based f(l) here is the manuscript's f(l+1). Every initial segment of f occurs on
some complete budget diagonal since α h eventually exceeds that segment length. -/
namespace UniqueSums
open scoped BigOperators Classical

noncomputable def fixedDemand {r : ℕ} (α : Fin r→ℝ) (f : ℕ→ℝ) (hf : Antitone f)
    (hp : ∀ l,0≤f l) : DemandArray r α where
  demand i n k := if k≤⌊α i*n⌋₊ then f (k-1) else 0
  nonneg i n k := by split <;> simp_all
  beyond i n k h := ite_eq_right (by omega)
  mono i n k l _ h := by
    split <;> split <;> first | exact hf (by omega) | exact hp _ | omega | rfl

theorem shift_diagonal (f : ℕ→ℝ) (h N : ℕ) :
    ∑ n ∈ Finset.Ioc h N,f n = ∑ q ∈ Finset.range (N-h),f (h+1+q) := by
  have H : Finset.Ioc h N = Finset.Ico (h+1) (N+1) := by ext n; simp only [Finset.mem_Ioc,Finset.mem_Ico]; omega
  rw [H,Finset.sum_Ico_eq_sum_range]; simp

theorem fixed_budget_iff {r : ℕ} (hr : 0<r) (α : Fin r→ℝ) (hα : ∀ i,0<α i)
    (f : ℕ→ℝ) (hf : Antitone f) (hp : ∀ l,0≤f l) :
    BoundedBudget (fixedDemand α f hf hp) ↔ Summable f := by
  classical
  constructor
  · intro H
    let i : Fin r := ⟨0,hr⟩
    obtain ⟨D,hD⟩ := H i
    apply summable_of_sum_range_le hp (c:=D)
    intro L
    obtain ⟨h,hh⟩ := exists_nat_gt ((L:ℝ)/α i)
    have h' := (div_lt_iff₀ (hα i)).mp hh
    have H' := hD h (h+L)
    rw [shift_diagonal] at H'
    simp only [Nat.add_sub_cancel_left] at H'
    apply le_trans (b:=∑ q∈Finset.range L,(fixedDemand α f hf hp).demand i (h+1+q) (h+1+q-h)) _ H'
    apply Finset.sum_le_sum; intro q hq; have hl := Finset.mem_range.mp hq
    have hqd : h+1+q-h=q+1 := by omega
    have hdom : q+1≤⌊α i*(h+1+q:ℕ)⌋₊ := by
      apply Nat.le_floor; have he : (q+1:ℕ)≤(L:ℝ) := by exact_mod_cast (show q+1≤L by omega)
      have hle : (h:ℝ)≤(h+1+q:ℕ) := by exact_mod_cast (show h≤h+1+q by omega)
      have hh' := mul_le_mul_of_nonneg_left hle (hα i).le
      linarith
    dsimp only [fixedDemand]; rw [hqd,ite_eq_left hdom]; simp
  · intro H i; refine ⟨∑' q,f q,?_⟩; intro h N
    rw [shift_diagonal]
    calc _ ≤ ∑ q∈Finset.range (N-h),f q := by
           apply Finset.sum_le_sum; intro q _
           have hqd : h+1+q-h=q+1 := by omega
           dsimp only [fixedDemand]; rw [hqd]; split <;> simp_all
         _ ≤ _ := H.sum_le_tsum _ (fun j _ => hp j)

theorem fixed_profile_attainable {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i,α i=1) (f : ℕ→ℝ) (hf : Antitone f)
    (hp : ∀ l,0<f l) : (∃ A,Realizes (fixedDemand α f hf (fun l=>(hp l).le)) A) ↔ Summable f :=
  (exact_dyadic_criterion hr hα hs _).trans (fixed_budget_iff (by omega) α hα f hf _)

end UniqueSums
