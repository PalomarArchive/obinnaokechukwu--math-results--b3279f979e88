module

public import UniqueSums.SummableProfile

@[expose] public section

/-! # A fixed-depth dyadic cell in every sufficiently high relative interval
Take the next aligned cell strictly after x. Its height is the original shell's height or
one higher if its left endpoint is a power of two. -/
namespace UniqueSums
open scoped BigOperators Classical

theorem relative_cell {c : ℝ} (hc : 0<c) :
    ∃ K : ℕ, ∀ n₀ : ℕ, ∃ X ≥ (1:ℝ), ∀ x≥X, ∃ n k j : ℕ,
    n₀≤n ∧ (k=K+1 ∨ k=K+2) ∧ 2^(k-1)≤j ∧ j<2^k ∧ x≤(2:ℝ)^n ∧
    x<((j*2^(n-k):ℕ):ℝ) ∧ (((j+1)*2^(n-k):ℕ):ℝ)≤(1+c)*x := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2/c) (by norm_num : (1:ℝ)<2)
  refine ⟨K,?_⟩; intro n₀
  refine ⟨(2:ℝ)^(n₀+K),one_le_pow₀ (by norm_num),?_⟩; intro x hx
  obtain ⟨q,hq,hq'⟩ := exists_nat_pow_near (le_trans (one_le_pow₀ (by norm_num : 1≤(2:ℝ))) hx)
    (by norm_num : (1:ℝ)<2)
  have hbig : n₀+K≤q := by
    by_contra! hh; have := pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show q+1≤n₀+K by omega)
    linarith
  let a:=q-K; have he : a+K=q := Nat.sub_add_cancel (by omega)
  let t := (2:ℝ)^a
  have ht : 0<t := by positivity
  have hbase : (2:ℝ)^q=t*2^K := by rw [←he,pow_add]
  have hbase' : (2:ℝ)^(q+1)=t*2^(K+1) := by rw [pow_succ,hbase,pow_succ]; ring
  let j := ⌊x/t⌋₊+1
  have hz : 0≤x/t := div_nonneg (le_trans (by positivity) hq) ht.le
  have hleft : x<j*t := by have H:=(div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x/t)); simpa [j] using H
  have hright : (j+1:ℕ)*t≤(1+c)*x := by
    have H:= (le_div_iff₀ ht).mp (Nat.floor_le hz)
    have H' := mul_le_mul_of_nonneg_right (le_of_lt ((div_lt_iff₀ hc).mp hK)) ht.le
    have H'' := mul_le_mul_of_nonneg_left (hbase ▸ hq : t*2^K≤x) hc.le
    dsimp [j]; push_cast; nlinarith
  have hlo : 2^K≤j := by
    have H : (2:ℝ)^K≤x/t := (le_div_iff₀ ht).mpr (by rw [hbase] at hq; linarith)
    have H' : (2:ℕ)^K≤⌊x/t⌋₊ := Nat.le_floor (by exact_mod_cast H)
    dsimp [j]; omega
  have hhi : j≤2^(K+1) := by
    have H : x/t<(2:ℝ)^(K+1) := (div_lt_iff₀ ht).mpr (by rw [hbase'] at hq'; linarith)
    have H' := (Nat.floor_le hz).trans_lt H
    have H'' : ⌊x/t⌋₊<(2:ℕ)^(K+1) := by exact_mod_cast H'
    dsimp [j]; omega
  have hl (n k : ℕ) (h : n-k=a) : x<((j*2^(n-k):ℕ):ℝ) ∧ (((j+1)*2^(n-k):ℕ):ℝ)≤(1+c)*x := by
    rw [h]; push_cast; exact ⟨hleft,by simpa using hright⟩
  by_cases hj : j<2^(K+1)
  · exact ⟨q+1,K+1,j,by omega,Or.inl rfl,by simpa using hlo,hj,hq'.le, hl _ _ (by omega)⟩
  · have heq := le_antisymm hhi (Nat.le_of_not_gt hj)
    exact ⟨q+2,K+2,j,by omega,Or.inr rfl,by simpa using heq.ge,
      by rw [heq]; exact Nat.pow_lt_pow_right (by decide) (by omega),
      hq'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)),hl _ _ (by omega)⟩

theorem cell_le_increment (A : Set ℕ) {x y : ℝ} {n k j : ℕ} (hxy : x≤y)
    (hl : x<((j*2^(n-k):ℕ):ℝ)) (hr : (((j+1)*2^(n-k):ℕ):ℝ)≤y) :
    ((dyadicCell A n k j).card:ℝ)≤prefCount A y-prefCount A x := by
  apply lower_count_of_embedding hxy id Function.injective_id
  intro a ha; obtain ⟨hz,hm⟩:=Finset.mem_filter.mp ha
  obtain ⟨h1,h2⟩:=Finset.mem_Ico.mp hz
  exact ⟨hm,hl.trans_le (by exact_mod_cast h1),(by exact_mod_cast h2 : (a:ℝ)<((j+1)*2^(n-k):ℕ)).le.trans hr⟩

theorem relative_from_cells (A : Set ℕ) {α : ℝ} (f : ℕ→ℝ) (hf : Antitone f) (hp : ∀ l,0<f l)
    {C : ℝ} (hC : 0<C) (hcell : ∀ n k j : ℕ,1≤n → 1≤k → k≤⌊α*n⌋₊ → 2^(k-1)≤j → j<2^k →
      ⌊C*(2:ℝ)^(α*n-k)*f (k-1)⌋₊≤(dyadicCell A n k j).card)
    (hi : 0<α) (c : ℝ) (hc : 0<c) :
    ∃ b>(0:ℝ), ∃ X : ℝ, ∀ x≥X, b*x^α≤prefCount A ((1+c)*x)-prefCount A x := by
  obtain ⟨K,HK⟩:=relative_cell hc
  let b:=C*f (K+1)/(2:ℝ)^(K+2)
  have hbp : 0<b := by dsimp [b]; positivity [hp (K+1)]
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt ((K+2:ℕ)/(α))
  obtain ⟨n₁,hn₁⟩:=pow_unbounded_of_one_lt (2/b) (Real.one_lt_rpow (by norm_num : 1<(2:ℝ)) hi)
  obtain ⟨X,hX,hcover⟩:=HK (max (max n₀ 1) n₁)
  refine ⟨b/2,by positivity,X,?_⟩; intro x hx
  obtain ⟨n,k,j,hn,hk,hj,hj',hxn,hlo,hhi⟩:=hcover x hx
  have hks : 1≤k ∧ k≤K+2 := by omega
  have had : k≤⌊α*n⌋₊ := by
    apply Nat.le_floor
    have h1 : (k:ℝ)≤(K+2:ℕ) := by exact_mod_cast hks.2
    have h2 := (div_lt_iff₀ hi).mp hn₀
    have h3 := mul_le_mul_of_nonneg_left (by exact_mod_cast (show n₀≤n by omega) : (n₀:ℝ)≤n) hi.le
    linarith
  have H := hcell n k j (by omega) hks.1 had hj hj'
  have HF := Nat.lt_floor_add_one (C*(2:ℝ)^(α*n-k)*f (k-1))
  have HN := cell_le_increment A (by nlinarith [mul_pos hc (show 0<x by linarith)])
    hlo hhi
  have hf' := hf (show k-1≤K+1 by omega)
  have hl : b*(2:ℝ)^(α*n)≤C*(2:ℝ)^(α*n-k)*f (k-1) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    have powL := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hks.2
    dsimp [b]
    have hr := div_le_div_of_nonneg_left (mul_nonneg hC.le (hp (K+1)).le)
      (by positivity : 0<(2:ℝ)^k) powL
    have hr' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf' hC.le) (by positivity : 0≤(2:ℝ)^k)
    convert mul_le_mul_of_nonneg_right (hr.trans hr') (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (α*n)) using 1; ring
  have h2 : 2 ≤ b*(2:ℝ)^(α*n) := by
    have HH := hn₁.trans_le (pow_le_pow_right₀ (Real.one_lt_rpow (by norm_num : 1<(2:ℝ)) hi).le (show n₁≤n by omega))
    rw [Real.rpow_mul (by norm_num),Real.rpow_natCast,mul_comm]
    exact ((div_lt_iff₀ hbp).mp HH).le
  have hex : x^(α)≤(2:ℝ)^(α*n) := by
    rw [mul_comm (α),Real.rpow_mul (by norm_num),Real.rpow_natCast]
    exact Real.rpow_le_rpow (by linarith) hxn hi.le
  have H' : (⌊C*(2:ℝ)^(α*n-k)*f (k-1)⌋₊:ℝ)≤(dyadicCell A n k j).card := by exact_mod_cast H
  nlinarith [mul_le_mul_of_nonneg_left hex hbp.le]

theorem relative_profile {r : ℕ} {α : Fin r→ℝ} (f : ℕ→ℝ) (hf : Antitone f) (hp : ∀ l,0<f l)
    {A : Fin r→Set ℕ} (hr : Realizes (fixedDemand α f hf (fun l=>(hp l).le)) A)
    (i : Fin r) (hi : 0<α i) (c : ℝ) (hc : 0<c) :
    ∃ b>(0:ℝ), ∃ X : ℝ, ∀ x≥X, b*x^(α i)≤prefCount (A i) ((1+c)*x)-prefCount (A i) x := by
  obtain ⟨_,_,_,C,hC,hcell⟩:=hr
  apply relative_from_cells (A i) f hf hp hC _ hi c hc
  intro n k j hn hk hd hl hu
  simpa only [fixedDemand,ite_eq_left hd] using hcell i n k j hn hk hd hl hu

end UniqueSums
