module

public import UniqueSums.CoverageEncoder
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! # Uniform coverage at every real cut
For a set of nonnegative integers the points strictly below x are exactly those below
the natural ceiling of x. Thus the limiting statement here uses literal real x. -/
namespace UniqueSums
open Filter Topology
open scoped BigOperators Classical

noncomputable def cutCount (T : Set ℕ) (x : ℝ) : ℕ :=
  ((Finset.range ⌈x⌉₊).filter (·∈T)).card

noncomputable def lowerDensity (T : Set ℕ) : ℝ := liminf (fun x : ℝ => (cutCount T x:ℝ)/x) atTop

theorem coverage_parameters (r : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ L : ℕ, 0<L ∧ ∃ η>(0:ℝ), η<1/2 ∧
      2*((2*r:ℝ)/(2:ℝ)^L+r*L*η)≤ε := by
  obtain ⟨l,H⟩:=pow_unbounded_of_one_lt ((8*(r:ℝ)+1)/ε) (by norm_num : (1:ℝ)<2)
  let L:=l+1
  have hpow : 0<(2:ℝ)^L := by positivity
  have hh : (8*(r:ℝ)+1)/ε ≤(2:ℝ)^L := H.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [L]; omega))
  let η:=min (1/4) (ε/(8*((r:ℝ)+1)*((L:ℝ)+1)))
  have pos : 0<η := lt_min (by norm_num) (by positivity)
  have load : η*(8*((r:ℝ)+1)*((L:ℝ)+1))≤ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have price : (2*(r:ℝ))/(2:ℝ)^L≤ε/4 := by
    apply (div_le_iff₀ hpow).mpr
    have h1 := (div_le_iff₀ he).mp hh; linarith
  have hprice : r*(L:ℝ)*η≤ε/4 := by
    have h1 : 0≤η*(r:ℝ) := by positivity
    have h2 : 0≤η*(L:ℝ) := by positivity
    have h3 : 0≤r*(L:ℝ)*η := by positivity
    nlinarith
  exact ⟨L,by dsimp [L]; omega,η,pos,(min_le_left ..).trans_lt (by norm_num),by linarith⟩

theorem rank_eventually_large {r : ℕ} (o : ℕ→Fin r) (α : Fin r→ℝ) (R : ℝ)
    (ha : ∀ i,0<α i) (hb : ∀ i n, |(freeCount o i n:ℝ)-α i*n|≤R) (L : ℕ) :
    ∃ n₀ : ℕ,∀ n≥n₀,∀ i,L≤freeCount o i n := by
  classical
  choose M hM using fun i => exists_nat_gt (((L:ℝ)+R)/α i)
  refine ⟨∑ i,M i,?_⟩; intro n hn i
  have hi:=Finset.single_le_sum (s:=Finset.univ) (f:=M) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h1:=mul_le_mul_of_nonneg_left (by exact_mod_cast hi.trans hn : (M i:ℝ)≤n) (ha i).le
  have h2 := (div_lt_iff₀ (ha i)).mp (hM i)
  have h3 := (abs_le.mp (hb i n)).1
  exact_mod_cast (show (L:ℝ)≤freeCount o i n by linarith)

theorem coverage_density {r : ℕ} (A : Fin r→Set ℕ) (o : ℕ→Fin r) {L : ℕ} (hL : 0<L)
    {η ε : ℝ} (he : 0≤η) (price : 2*((2*r:ℝ)/(2:ℝ)^L+r*L*η)≤ε)
    (E : ∀ i,CoverEncoder o i (A i) η) (hu : UniqueSumsFamily A)
    (eventuallyRank : ∃ n₀ : ℕ,∀ n≥n₀,∀ i,L≤freeCount o i n) :
    1-ε≤lowerDensity (sumFamily A) := by
  have bounded : atTop.IsBoundedUnder (·≤·) (fun x : ℝ => (cutCount (sumFamily A) x:ℝ)/x) := by
    apply isBoundedUnder_of_eventually_le (a:=2); filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have count : cutCount (sumFamily A) x≤⌈x⌉₊ := by simpa [cutCount] using Finset.card_le_card (Finset.filter_subset (·∈sumFamily A) (Finset.range ⌈x⌉₊))
    apply (div_le_iff₀ (by linarith : 0<x)).mpr
    have h := Nat.ceil_lt_add_one (show 0≤x by linarith)
    linarith [show (cutCount (sumFamily A) x:ℝ)≤⌈x⌉₊ by exact_mod_cast count]
  apply le_liminf_of_le bounded.isCoboundedUnder_ge
  obtain ⟨n₀,hrank⟩:=eventuallyRank
  filter_upwards [eventually_ge_atTop ((2:ℝ)^(max n₀ L))] with x hx
  have hx1 := (one_le_pow₀ (by norm_num : 1≤(2:ℝ))).trans hx
  obtain ⟨q,hq,hq'⟩:=exists_nat_pow_near hx1 (by norm_num : (1:ℝ)<2)
  have hN : max n₀ L≤q := by
    by_contra! hh
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show q+1≤max n₀ L by omega)
    linarith
  let N:=q+1
  have hi : (2:ℝ)^N≤2*x := by dsimp [N]; rw [pow_succ]; linarith
  have hc : ⌈x⌉₊≤2^N := Nat.ceil_le.mpr (by exact_mod_cast hq'.le)
  have hs:=finite_coverage A o he E hu hc hL (show L≤N by dsimp [N]; omega) (hrank _ (by dsimp [N]; omega))
  have hd : (2:ℝ)^(N-L)=(2:ℝ)^N / (2:ℝ)^L := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel (show L≤N by dsimp [N]; omega)]
  rw [hd] at hs
  change 1-ε≤(cutCount (sumFamily A) x:ℝ)/x
  apply (le_div_iff₀ (by linarith : 0<x)).mpr
  have hcost := mul_le_mul_of_nonneg_right hi (by positivity : 0≤(2*(r:ℝ))/(2:ℝ)^L+r*L*η)
  have hpaid:= mul_le_mul_of_nonneg_right price (show 0≤x by linarith)
  change (⌈x⌉₊:ℝ)≤(cutCount (sumFamily A) x:ℝ)+_+_ at hs
  let P := (2*(r:ℝ))/(2:ℝ)^L+r*L*η
  have H0 : x≤cutCount (sumFamily A) x + (2:ℝ)^N*P :=
    (Nat.le_ceil x).trans (hs.trans_eq (by dsimp [P]; ring))
  have H1 : (2:ℝ)^N*P≤ε*x := hcost.trans ((by ring : 2*x*P=2*P*x).le.trans hpaid)
  linarith only [H0,H1]

theorem near_full_coverage {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (ha : ∀ i,0<α i) (hs : ∑ i,α i=1) (u : DemandArray r α) (HB : BoundedBudget u)
    {ε : ℝ} (he : 0<ε) :
    ∃ A : Fin r→Set ℕ,Realizes u A ∧ 1-ε≤lowerDensity (sumFamily A) ∧
      ∀ q : Fin r→ℤ,(∀ i,Odd (q i)) →
        Function.Injective (fun v : (i : Fin r)→A i => ∑ i,q i*((v i).val:ℤ)) := by
  classical
  obtain ⟨L,hL,η,hη,hη',price⟩:=coverage_parameters r he
  obtain ⟨o,hbal⟩:=balanced_position_partition (by omega : 0<r) ha hs
  have hia (i) : α i≤1 := by
    rw [←hs]; simpa using Finset.single_le_sum (f:=α) (fun j _ => (ha j).le) (Finset.mem_univ i)
  choose D hD using augmented_budget HB
  choose c hc E hsp using fun i=>make_sparse_schedule (augmented u) i o r (hbal i) (ha i) hη hη' (hD i)
  let en:=fun i=>(E i).some
  let A:=fun i=>(en i).outputs
  have fact (i) := schedule_facts u i o r (hbal i) (ha i) (hia i) (hc i) (en i)
  have supp (i) := (fact i).2.1
  have ordinary : UniqueSumsFamily A:=natural_sums_injective o supp
  obtain ⟨j,_,hm⟩:=Finset.exists_min_image Finset.univ c
    (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  refine ⟨A,⟨fun i=>(fact i).1,fun i=>(fact i).2.2.1,ordinary,c j,hc j,?_⟩,
    coverage_density A o hL hη.le price (fun i=>(en i).asEncoder (hsp i)) ordinary (rank_eventually_large o α r ha hbal L),
    natural_forms_injective o supp⟩
  intro i n k l _ hk had _ hj
  have hkn : k≤n := by
    apply le_trans had
    have h := (Nat.floor_le (mul_nonneg (ha i).le (Nat.cast_nonneg n))).trans
      (mul_le_mul_of_nonneg_right (hia i) (Nat.cast_nonneg n))
    rw [one_mul] at h; exact_mod_cast h
  apply le_trans _ ((fact i).2.2.2 n k l hk hkn hj)
  apply Nat.floor_mono; apply mul_le_mul_of_nonneg_right _ (u.nonneg ..)
  exact mul_le_mul_of_nonneg_right (hm i (Finset.mem_univ i)) (by positivity)

end UniqueSums
