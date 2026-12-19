module

public import UniqueSums.RelativeCells
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # A nonempty cell at the gap scale
The admissible part of a fixed diagonal lies in (h,h/(1−α)]. A reciprocal-height
demand therefore costs at most 1/(1−α), yet fills cells of length O(n·2^((1−α)n)). -/
namespace UniqueSums
open scoped BigOperators Classical
open Filter Topology

theorem exponent_lt_one {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i,α i=1) (i : Fin r) : α i<1 := by
  have hE : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp; omega)
  have h := Finset.sum_pos (f := α) (fun j _ => hα j) hE
  have h' := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  linarith

noncomputable def gapDemand {r : ℕ} (α : Fin r→ℝ) : DemandArray r α where
  demand i n k := if k≤⌊α i*n⌋₊ then 1/(n:ℝ) else 0
  nonneg i n k := by split <;> positivity
  beyond i n k h := ite_eq_right (by omega)
  mono i n k l _ h := by split <;> split <;> first | rfl | omega | positivity

theorem gap_budget {r : ℕ} {α : Fin r→ℝ} (ha : ∀ i,0<α i) (hb : ∀ i,α i<1) :
    BoundedBudget (gapDemand α) := by
  classical
  intro i
  let g := 1-α i
  have hg : 0<g := by dsimp [g]; linarith [hb i]
  refine ⟨1/g,?_⟩; intro h N
  let S := (Finset.Ioc h N).filter (fun n : ℕ => n-h≤⌊α i*n⌋₊)
  have he (n) (hn : n∈S) : (h:ℕ)<n ∧ g*(n:ℝ)≤h := by
    obtain ⟨hin,hd⟩:=Finset.mem_filter.mp hn
    have H := (Finset.mem_Ioc.mp hin).1
    have he' := (show ((n-h:ℕ):ℝ)≤⌊α i*n⌋₊ by exact_mod_cast hd).trans
      (Nat.floor_le (mul_nonneg (ha i).le (Nat.cast_nonneg n)))
    rw [Nat.cast_sub H.le] at he'; refine ⟨H,?_⟩; dsimp [g]; linarith
  have hc : S.card≤⌊(h:ℝ)/g⌋₊ := by
    have hsub : S ⊆ Finset.Ioc (0:ℕ) ⌊(h:ℝ)/g⌋₊ := by
      intro n hn; apply Finset.mem_Ioc.mpr; refine ⟨by have := (he n hn).1; omega,?_⟩
      apply Nat.le_floor; exact (le_div_iff₀ hg).mpr (by simpa [mul_comm] using (he n hn).2)
    simpa using Finset.card_le_card hsub
  change ∑ n ∈ Finset.Ioc h N,(if n-h≤⌊α i*n⌋₊ then 1/(n:ℝ) else 0)≤_
  rw [←Finset.sum_filter]
  change ∑ n ∈ S,1/(n:ℝ)≤_
  by_cases hh : h=0
  · subst h
    have : S=∅ := Finset.card_eq_zero.mp (by simpa using hc)
    simp [this,hg.le]
  · have hp : 0<(h:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh
    calc _ ≤ ∑ _n∈S,1/(h:ℝ) := by
           apply Finset.sum_le_sum; intro n hn
           apply one_div_le_one_div_of_le hp; exact_mod_cast (he n hn).1.le
         _ = S.card/(h:ℝ) := by simp [div_eq_mul_inv]
         _ ≤ ((h:ℝ)/g)/h := div_le_div_of_nonneg_right
           ((by exact_mod_cast hc : (S.card:ℝ)≤⌊(h:ℝ)/g⌋₊).trans (Nat.floor_le (by positivity))) hp.le
         _ = _ := by field_simp

/-- The choice of cell depth uses only the reciprocal bound; its witness can also have
stronger demands in other respects. -/
theorem reciprocal_filled_cells {A : Set ℕ} {α c : ℝ} (ha : 0<α) (ha' : α<1) (hc : 0<c)
    (hd : ∀ n k j : ℕ, 1≤n → 1≤k → k≤⌊α*n⌋₊ → 2^(k-1)≤j → j<2^k →
      ⌊c*(2:ℝ)^(α*n-k)/(n:ℝ)⌋₊≤(dyadicCell A n k j).card) :
    ∃ C>(0:ℝ), ∃ n₀ : ℕ, ∀ n≥n₀, ∃ k : ℕ, 1≤k ∧ k≤n ∧
      (2:ℝ)^(n-k)≤C*n*(2:ℝ)^((1-α)*n) ∧
      ∀ j, 2^(k-1)≤j → j<2^k → (dyadicCell A n k j).Nonempty := by
  let d:=min c 1
  have hp : 0<d := lt_min hc (by norm_num)
  have hp' : d≤1 := min_le_right ..; have hpc : d≤c := min_le_left ..
  let q:=(2:ℝ)^α
  have hq : 1<q := Real.one_lt_rpow (by norm_num) ha
  have H := (tendsto_pow_const_div_const_pow_of_one_lt 1 hq).eventually_lt_const (show 0<d/2 by positivity)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 H
  refine ⟨2/d,by positivity,max 1 n₀,?_⟩; intro n hn
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hQ : q^n=(2:ℝ)^(α*n) := by rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
  have Hn := hn₀ n (by omega)
  change (n:ℝ)^1/q^n<d/2 at Hn
  rw [pow_one,hQ] at Hn
  let X := d*(2:ℝ)^(α*n)/n
  have hx : 2<X := by
    apply (lt_div_iff₀ hN).mpr
    have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp Hn; linarith
  obtain ⟨k,hk,hk'⟩:=exists_nat_pow_near (by linarith : 1≤X) (by norm_num : (1:ℝ)<2)
  have hkp : 1≤k := by
    by_contra! z
    have zz : k=0 := by omega
    rw [zz] at hk'
    norm_num at hk'
    linarith
  have hx' : X≤(2:ℝ)^(α*n) := by
    apply (div_le_iff₀ hN).mpr
    have H1 : d≤(n:ℝ) := hp'.trans (by exact_mod_cast (show 1≤n by omega))
    simpa only [mul_comm d, mul_comm (n:ℝ)] using
      mul_le_mul_of_nonneg_left H1 (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) _)
  have hd' : (k:ℝ)≤α*n := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : 1<(2:ℝ))).mp
    rw [Real.rpow_natCast]; exact hk.trans hx'
  have hkn : k≤n := by have := mul_le_mul_of_nonneg_right ha'.le (Nat.cast_nonneg n); exact_mod_cast (show (k:ℝ)≤n by linarith)
  refine ⟨k,hkp,hkn,?_,?_⟩
  · have pk : (2:ℝ)^k>0 := by positivity
    have pn : (2:ℝ)^(n-k) * 2^k=2^n := by rw [←pow_add,Nat.sub_add_cancel hkn]
    have p : (2:ℝ)^((1-α)*n) * 2^(α*n)=2^n := by
      rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),show (1-α)*(n:ℝ)+α*n=n by ring,Real.rpow_natCast]
    have H1 : d*(2:ℝ)^(α*n)<(2:ℝ)^k*2*n := (div_lt_iff₀ hN).mp (by simpa [pow_succ] using hk')
    have HH := mul_le_mul_of_nonneg_right H1.le (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) ((1-α)*n))
    apply le_of_mul_le_mul_right _ (mul_pos pk hp)
    calc (2:ℝ)^(n-k)*(2^k*d)=d*(2:ℝ)^n := by linear_combination d*pn
         _ = d*(2:ℝ)^(α*n)*2^((1-α)*n) := by linear_combination -d*p
         _ ≤ _ := HH
         _ = _ := by field_simp
  · intro j hj hj'
    apply Finset.card_pos.mp
    apply le_trans _ (hd n k j (by omega) hkp (Nat.le_floor hd') hj hj')
    apply Nat.le_floor
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    have H1 := (le_div_iff₀ hN).mp hk
    have H2 := mul_le_mul_of_nonneg_right hpc (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) (α*n))
    have H3 : 0<(2:ℝ)^k := by positivity
    apply (le_div_iff₀ hN).mpr
    rw [show c*((2:ℝ)^(α*n)/2^k)=c*(2:ℝ)^(α*n)/2^k by ring]
    apply (le_div_iff₀ H3).mpr
    norm_num
    linarith only [H1,H2]
end UniqueSums
