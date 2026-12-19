module

public import UniqueSums.CountRates
public import UniqueSums.Counts
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-! # Integer and real cutoffs give the same extrema
Nat.floor maps the real tail filter onto the natural tail filter; its right
inverse is the inclusion of the natural numbers. The denominator perturbation
floor(x)/x and its square root both converge to one. -/
namespace UniqueSums.Extremal
open Filter Topology

theorem floor_filter : map (fun x : ℝ => ⌊x⌋₊) atTop=atTop :=
  map_eq_of_inverse (fun n : ℕ => (n:ℝ)) (by funext n; simp)
    tendsto_nat_floor_atTop tendsto_natCast_atTop_atTop

private theorem transfer_factor (u : ℕ→ℝ) (v : ℝ→ℝ) (hp : ∀ n,0≤u n) {B : ℝ} (hub : ∀ n, u n≤B)
    (hv : Tendsto v atTop (𝓝 1)) (vp : 0≤ᶠ[atTop] v) :
    limsup ((u ∘ (fun x : ℝ => ⌊x⌋₊))*v) atTop=limsup u atTop ∧
    liminf ((u ∘ (fun x : ℝ => ⌊x⌋₊))*v) atTop=liminf u atTop := by
  let w:=u ∘ (fun x : ℝ => ⌊x⌋₊)
  have hw : (0:ℝ→ℝ)≤ᶠ[atTop] w := Eventually.of_forall fun x=>hp _
  have hb := isBoundedUnder_of_eventually_le (a:=B) (f:=atTop) (u:=w) (Eventually.of_forall fun x=>hub _)
  have vb : atTop.IsBoundedUnder (·≤·) v := isBoundedUnder_of_eventually_le (a:=2) ((hv.eventually_lt_const (by norm_num : (1:ℝ)<2)).mono fun _ h=>h.le)
  have sup : limsup w atTop=limsup u atTop := by unfold w limsup; rw [←map_map,floor_filter]
  have inf : liminf w atTop=liminf u atTop := by unfold w liminf; rw [←map_map,floor_filter]
  have lo:=le_limsup_mul hw.frequently hb vp vb
  have hi:=limsup_mul_le hw.frequently hb vp vb
  have lo' :=le_liminf_mul hw hb vp vb.isCoboundedUnder_ge
  have hi' :=liminf_mul_le vp vb hw hb.isCoboundedUnder_ge
  rw [hv.limsup_eq,mul_one,sup] at hi; rw [hv.liminf_eq,mul_one,sup] at lo
  rw [hv.liminf_eq,mul_one,inf] at lo'; rw [hv.limsup_eq,one_mul,inf,mul_comm] at hi'
  exact ⟨le_antisymm hi lo,le_antisymm hi' lo'⟩

private theorem count_floor (A : Set ℕ) {x : ℝ} (hx : 0≤x) : prefCount A x=(initial A ⌊x⌋₊).card := by
  have H : prefFin A x=initial A ⌊x⌋₊ := by
    ext j; rw [UniqueSums.mem_prefix,mem_prefix,Nat.le_floor_iff hx]; exact and_comm
  rw [prefCount,H]

theorem real_cut_rates {A B : Set ℕ} (hu : PairUnique A B) :
    limsup (fun x : ℝ => prefCount A x*prefCount B x/x) atTop=SP A B ∧
    liminf (fun x : ℝ => min (prefCount A x) (prefCount B x)/Real.sqrt x) atTop=IN A B := by
  let v:=fun x : ℝ => (⌊x⌋₊:ℝ)/x
  have hv : Tendsto v atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have vp : 0≤ᶠ[atTop] v := by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; exact div_nonneg (Nat.cast_nonneg _) hx
  have vs : Tendsto (Real.sqrt ∘ v) atTop (𝓝 1) := by simpa [Function.comp_def] using hv.sqrt
  have hs (n) : pairRate A B n≤3 ∧ minRate A B n≤Real.sqrt 3 := by
    rcases n with _|n
    · simp [pairRate,minRate]
    · have h : 1/(n+1:ℕ)≤(1:ℝ) := by apply (div_le_iff₀ (by positivity)).mpr; simp
      have h' := (rate_bounds hu (n+1)).2
      exact ⟨h'.1.trans (by linarith),h'.2.2.trans (Real.sqrt_le_sqrt (by linarith))⟩
  have pu := (transfer_factor _ v (fun n=>(rate_bounds hu n).1) (fun n=>(hs n).1) hv vp).1
  have mi := (transfer_factor _ (Real.sqrt ∘ v) (fun n=>(rate_bounds hu n).2.2.1) (fun n=>(hs n).2) vs
    (Eventually.of_forall fun x=>Real.sqrt_nonneg _)).2
  refine ⟨(limsup_congr ?_).trans pu,(liminf_congr ?_).trans mi⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hn : 0<(⌊x⌋₊:ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hx)
    change prefCount A x*prefCount B x/x=pairRate A B ⌊x⌋₊*v x
    rw [count_floor A (by linarith),count_floor B (by linarith)]
    dsimp [pairRate,P,square,v]; rw [Finset.card_product]; push_cast; field_simp
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hn : 0<(⌊x⌋₊:ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hx)
    change min (prefCount A x) (prefCount B x)/Real.sqrt x=minRate A B ⌊x⌋₊*Real.sqrt (v x)
    rw [count_floor A (by linarith),count_floor B (by linarith)]
    dsimp [minRate,F,v]; rw [Real.sqrt_div hn.le,Nat.cast_min]; field_simp

end UniqueSums.Extremal
