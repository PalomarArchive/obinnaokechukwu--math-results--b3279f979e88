module

public import UniqueSums.TwoScales
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! # The actual upper and lower limiting counting rates -/
namespace UniqueSums.Extremal
open Filter Topology
noncomputable def pairRate (A B : Set ℕ) (n : ℕ) : ℝ := (P A B n:ℝ)/n
noncomputable def minRate (A B : Set ℕ) (n : ℕ) : ℝ := (F A B n:ℝ)/Real.sqrt n
noncomputable def SP (A B : Set ℕ) := limsup (pairRate A B) atTop
noncomputable def IN (A B : Set ℕ) := liminf (minRate A B) atTop

theorem rate_bounds {A B : Set ℕ} (hu : PairUnique A B) (n : ℕ) :
    0≤pairRate A B n ∧ pairRate A B n≤2+1/(n:ℝ) ∧ 0≤minRate A B n ∧ minRate A B n≤Real.sqrt (2+1/(n:ℝ)) := by
  have pair := pair_bound hu n
  have p' : (P A B n:ℝ)≤2*(n:ℝ)+1 := by exact_mod_cast pair
  have hmin : (F A B n)^2≤P A B n := by
    rw [P,square,Finset.card_product,pow_two]
    exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have hmin' : (F A B n:ℝ)^2≤(P A B n:ℝ) := by exact_mod_cast hmin
  by_cases hz : n=0
  · subst n; norm_num [pairRate,minRate]
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hp : pairRate A B n≤2+1/(n:ℝ) := by
    unfold pairRate; apply (div_le_iff₀ hn).mpr; field_simp; linarith
  refine ⟨by dsimp [pairRate]; positivity,hp,by dsimp [minRate]; positivity,?_⟩
  have hf : 0≤minRate A B n := by dsimp [minRate]; positivity
  apply Real.le_sqrt_of_sq_le
  rw [minRate,div_pow,Real.sq_sqrt hn.le]
  exact (div_le_div_of_nonneg_right hmin' hn.le).trans hp

theorem extremal_subsequence {A B : Set ℕ} (hu : PairUnique A B) :
    ∃ N : ℕ→ℕ, Tendsto (pairRate A B ∘ N) atTop (𝓝 (SP A B)) ∧ Tendsto N atTop atTop := by
  have hpos := isBoundedUnder_of_eventually_ge (f:=atTop) (Eventually.of_forall (fun n=>(rate_bounds hu n).1))
  refine exists_seq_tendsto_limsup hpos.isCoboundedUnder_le ?_
  apply isBoundedUnder_of_eventually_le (a:=(3:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have H : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := (rate_bounds hu n).2.1
  exact h.trans (by have hh : 1/(n:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith); linarith)

theorem sp_le_two {A B : Set ℕ} (hu : PairUnique A B) : SP A B≤2 := by
  obtain ⟨N,hN,ht⟩:=extremal_subsequence hu
  have hh : Tendsto (fun j=>2 + 1/(N j:ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop)).add (tendsto_one_div_atTop_nhds_zero_nat.comp ht)
  exact le_of_tendsto_of_tendsto' hN hh (fun j=>(rate_bounds hu (N j)).2.1)

theorem in_range {A B : Set ℕ} (hu : PairUnique A B) : 0≤IN A B ∧ IN A B≤Real.sqrt 2 := by
  have hpos := isBoundedUnder_of_eventually_ge (f:=atTop) (Eventually.of_forall (fun n=>(rate_bounds hu n).2.2.1))
  have hsup : atTop.IsBoundedUnder (·≤·) (minRate A B) := by
    apply isBoundedUnder_of_eventually_le (a:=Real.sqrt 3)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h1 : 1≤(n:ℝ) := by exact_mod_cast hn
    have hh : 1/(n:ℝ)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (rate_bounds hu n).2.2.2.trans (Real.sqrt_le_sqrt (by linarith))
  obtain ⟨N,hN,ht⟩ := exists_seq_tendsto_liminf hsup.isCoboundedUnder_ge hpos
  have hh : Tendsto (fun j=>2+1/(N j:ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop)).add (tendsto_one_div_atTop_nhds_zero_nat.comp ht)
  exact ⟨ge_of_tendsto' hN (fun j=>(rate_bounds hu _).2.2.1),
    le_of_tendsto_of_tendsto' hN hh.sqrt (fun j=>(rate_bounds hu _).2.2.2)⟩

end UniqueSums.Extremal
