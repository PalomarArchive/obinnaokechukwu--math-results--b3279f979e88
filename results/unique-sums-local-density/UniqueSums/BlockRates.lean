module

public import UniqueSums.AlternatingBlocks
public import UniqueSums.CountRates

@[expose] public section

/-! # The lower minimum count and near-maximal product for the block examples -/
namespace UniqueSums.Extremal
open Filter Topology

theorem block_infinite (m : ℕ) (hm : 0<m) :
    (supported (blockSet m)).Infinite ∧ (supported (blockSet m)ᶜ).Infinite := by
  have spike (S : Set ℕ) (k : ℕ) (hk : k∈S) : 2^k ∈ supported S := by
    intro j hj; have he : j=k := by simpa [Nat.testBit_two_pow,eq_comm] using hj
    exact he ▸ hk
  constructor
  · apply Set.infinite_of_forall_exists_gt; intro x
    let j:=4*m*x
    have hf : j∈blockSet m := Or.inl (by simp [j,hm])
    exact ⟨2^j,spike _ _ hf,(show x≤j by dsimp [j]; nlinarith).trans_lt Nat.lt_two_pow_self⟩
  · apply Set.infinite_of_forall_exists_gt; intro x
    let j:=m+4*m*x
    have he : j%(4*m)=m := by rw [show j=m+(4*m)*x from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hf : j∈(blockSet m)ᶜ := by change ¬(j%(4*m)<m ∨ 3*m≤j%(4*m)); rw [he]; omega
    exact ⟨2^j,spike _ _ hf,(show x≤j by dsimp [j]; nlinarith).trans_lt Nat.lt_two_pow_self⟩

theorem block_minimum (m : ℕ) (hm : 0<m) :
    (2:ℝ)^(-((m:ℝ)+1)/2) ≤ IN (supported (blockSet m)) (supported (blockSet m)ᶜ) := by
  let S:=blockSet m; let A:=supported S; let B:=supported Sᶜ
  have hu := support_unique S
  have hb : atTop.IsBoundedUnder (·≤·) (minRate A B) := by
    apply isBoundedUnder_of_eventually_le (a:=Real.sqrt 3)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    apply (rate_bounds hu N).2.2.2.trans; apply Real.sqrt_le_sqrt
    have hn : 1≤(N:ℝ) := by exact_mod_cast hN
    have hx : 1/(N:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith); linarith
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hn : 1≤(N:ℝ) := by exact_mod_cast hN
  obtain ⟨n,hnl,hnh⟩:=exists_nat_pow_near hn (by norm_num : 1<(2:ℝ))
  have hnl' : 2^n≤N := by exact_mod_cast hnl
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos (by linarith : 0<(N:ℝ)))).mpr
  let a:=(positions S n).card; let b:=(positions Sᶜ n).card
  have min_bound (k : ℕ) (hk : n≤2*k+m) : (2:ℝ)^(-((m:ℝ)+1)/2)*Real.sqrt N≤(2:ℝ)^k := by
    have hi := Real.sqrt_le_sqrt hnh.le
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at hi
    calc _ ≤ (2:ℝ)^(-((m:ℝ)+1)/2)*2^(((n+1:ℕ):ℝ)*(1/2)) :=
             mul_le_mul_of_nonneg_left (by simpa only [Real.sqrt_eq_rpow] using hi) (by positivity)
         _ ≤ (2:ℝ)^(k:ℝ) := by
               rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
               apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
               have H : (n:ℝ)≤2*k+m := by exact_mod_cast hk
               push_cast; linarith
         _ = _ := Real.rpow_natCast ..
  have hstep (W : Set ℕ) : (2:ℝ)^(positions W n).card≤((initial (supported W) N).card:ℝ) := by
    exact_mod_cast dyadic_support W n hnl'
  have hA := (min_bound a (block_balance m hm n).1).trans (hstep S)
  have hB := (min_bound b (block_balance m hm n).2).trans (hstep Sᶜ)
  change _≤((min (initial A N).card (initial B N).card:ℕ):ℝ)
  rw [Nat.cast_min]; exact le_min hA hB

/-- Infinitely many explicit heights have product at least twice the ordinary 2^n count. -/
theorem block_product (m : ℕ) (hm : 0<m) :
    2/(1+1/(2:ℝ)^(2*m)) ≤ SP (supported (blockSet m)) (supported (blockSet m)ᶜ) := by
  let S:=blockSet m; let A:=supported S; let B:=supported Sᶜ
  have hu := support_unique S
  apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le (a:=(3:ℝ)) (by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    apply (rate_bounds hu N).2.1.trans; have hh : 1≤(N:ℝ) := by exact_mod_cast hn
    have H : 1/(N:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith); linarith))
  apply frequently_atTop.mpr; intro j
  let n:=(4*j+3)*m
  let N:=2^n+2^(n-2*m)
  refine ⟨N,(show j≤n by dsimp [n]; nlinarith).trans (Nat.lt_two_pow_self (n:=n)).le |>.trans (Nat.le_add_right ..),?_⟩
  obtain ⟨hown,hside⟩:=block_stop m hm j
  have hl := extra_support S n (n-2*m) hown hside
  have hr := dyadic_support Sᶜ n (show 2^n≤N from Nat.le_add_right ..)
  have product := Nat.mul_le_mul hl hr
  rw [←pow_add,add_assoc,complementary_counts,pow_add,pow_one] at product
  have Hp : 2*(2:ℝ)^n≤(P A B N:ℝ) := by
    rw [P,square,Finset.card_product]; exact_mod_cast product
  have hn : 2*m≤n := by dsimp [n]; nlinarith
  have eq : (2:ℝ)^n=2^(n-2*m)*(2:ℝ)^(2*m) := by rw [←pow_add,Nat.sub_add_cancel hn]
  change _≤(P A B N:ℝ)/N
  apply le_trans _ (div_le_div_of_nonneg_right Hp (Nat.cast_nonneg N))
  change _ ≤ (2*(2:ℝ)^n)/((2^n+2^(n-2*m):ℕ):ℝ)
  push_cast; apply le_of_eq
  field_simp
  nlinarith only [eq]

end UniqueSums.Extremal
