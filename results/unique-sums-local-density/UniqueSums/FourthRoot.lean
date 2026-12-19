module

public import UniqueSums.CountRates
public import UniqueSums.ScaleLimits

@[expose] public section

/-! # The universal sharp fourth-root upper bound
Use a sequence witnessing the product limsup. The two-scale inequality compares the minimum
count at s and at 32d. After dividing by their square roots its right side is
66 sqrt(d/(32s)); this normalization stays continuous even at zero limiting deficit. -/
namespace UniqueSums.Extremal
open Filter Topology

private theorem normalized_two {s d a b : ℝ} (hs : 0<s) (hd : 0<d)
    {L : ℝ} (hL : 0≤L) (ha : L*Real.sqrt s≤a) (hb : L*Real.sqrt (32*d)≤b)
    (hprod : a*b≤66*d) : L^2≤66*Real.sqrt (d/(32*s)) := by
  have hs' : 0<Real.sqrt s := Real.sqrt_pos_of_pos hs
  have hd' : 0<Real.sqrt (32*d) := Real.sqrt_pos_of_pos (by positivity)
  have he : Real.sqrt (d/(32*s))*(Real.sqrt s*Real.sqrt (32*d))=d := by
    rw [←Real.sqrt_mul hs.le,←Real.sqrt_mul (by positivity)]
    rw [show d/(32*s)*(s*(32*d))=d^2 by field_simp,Real.sqrt_sq hd.le]
  apply (mul_le_mul_iff_of_pos_right (mul_pos hs' hd')).mp
  calc L^2*(Real.sqrt s*Real.sqrt (32*d))=(L*Real.sqrt s)*(L*Real.sqrt (32*d)) := by ring
       _ ≤ a*b := mul_le_mul ha hb (by positivity) ((by positivity : 0≤L*Real.sqrt s).trans ha)
       _ ≤ 66*d := hprod
       _ = _ := by rw [mul_assoc,he]

private theorem fourth_square {δ : ℝ} (hδ : 0≤δ) :
    (5*δ^(1/4:ℝ))^2=25*Real.sqrt δ := by
  rw [mul_pow,pow_two (δ^(_ : ℝ)),←Real.rpow_add_of_nonneg hδ (by norm_num) (by norm_num),
    show (1/4:ℝ)+1/4=1/2 by norm_num,←Real.sqrt_eq_rpow]; ring

/-- The inequality in Theorem 3. It in fact needs no infinitude assumption. -/
theorem fourth_root_upper {A B : Set ℕ} (hu : PairUnique A B) :
    IN A B≤5*(2-SP A B)^(1/4:ℝ) := by
  let δ:=2-SP A B
  have hδ : 0≤δ := sub_nonneg.mpr (sp_le_two hu)
  have hI:=in_range hu
  have hroot : 0≤5*δ^(1/4:ℝ) := by positivity
  have eqsq := fourth_square hδ
  change IN A B≤5*δ^(1/4:ℝ)
  by_cases hlarge : 1/128≤δ
  · have H := Real.sq_sqrt hδ; have H' := Real.sqrt_nonneg δ
    have hh : 2≤25*Real.sqrt δ := by nlinarith
    have hh2:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    have := hI.2; nlinarith [sq_nonneg (IN A B-Real.sqrt 2)]
  by_contra! fail
  let L := (IN A B+5*δ^(1/4:ℝ))/2
  have hL : 0<L := by dsimp [L]; linarith
  have hLI : L<IN A B := by dsimp [L]; linarith
  have hLg : 5*δ^(1/4:ℝ)<L := by dsimp [L]; linarith
  have hbnd := isBoundedUnder_of_eventually_ge (f:=atTop) (Eventually.of_forall (fun n=>(rate_bounds hu n).2.2.1))
  have hbelow := eventually_lt_of_lt_liminf (show L<liminf (minRate A B) atTop from hLI) hbnd
  obtain ⟨N,hPr,hN⟩:=extremal_subsequence hu
  let s := fun j=>N j/4
  let d := fun j=>D A B (N j)+padding (N j)
  let y := fun j=>32*d j
  have hNnz := hN.eventually (eventually_gt_atTop (0:ℕ))
  have hDlim : Tendsto (fun j=>(D A B (N j):ℝ)/N j) atTop (𝓝 δ) := by
    have H := ((tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop)).add
      (tendsto_one_div_atTop_nhds_zero_nat.comp hN)).sub hPr
    have H' : (fun j => 2+1/(N j:ℝ)-(pairRate A B ∘ N) j) =ᶠ[atTop]
          (fun j=>(D A B (N j):ℝ)/N j) := by
      filter_upwards [hNnz] with j hj
      dsimp only [Function.comp_apply,D,pairRate]; rw [Nat.cast_sub (pair_bound hu _)]
      push_cast; field_simp
    simpa [δ] using H.congr' H'
  have hdlim : Tendsto (fun j=>(d j:ℝ)/N j) atTop (𝓝 δ) := by
    simpa only [d,Function.comp_apply,Nat.cast_add,add_div,add_zero] using hDlim.add (padding_norm.comp hN)
  have hslim : Tendsto (fun j=>(s j:ℝ)/N j) atTop (𝓝 (1/4:ℝ)) := quarter_norm.comp hN
  have hgap : ∀ᶠ j in atTop,y j<s j := by
    have H := ((tendsto_const_nhds (x:=(32:ℝ)) (f:=atTop)).mul hdlim).eventually_lt hslim
      (show 32*δ<1/4 by linarith)
    filter_upwards [hNnz,H] with j hn hj
    change 32*((d j:ℝ)/N j)<(s j:ℝ)/N j at hj
    rw [←mul_div_assoc] at hj
    exact_mod_cast (div_lt_div_iff_of_pos_right (show (0:ℝ)<N j by exact_mod_cast hn)).mp hj
  have hsInf : Tendsto s atTop atTop := (Nat.tendsto_div_const_atTop (by decide : 4≠0)).comp hN
  have hdInf : Tendsto d atTop atTop := tendsto_atTop_mono (fun j=>Nat.le_add_left _ _) (padding_grows.comp hN)
  have hyInf : Tendsto y atTop atTop := tendsto_atTop_mono (fun j=>show d j≤y j by dsimp [y]; omega) hdInf
  have hratio : Tendsto (fun j=>66*Real.sqrt ((d j:ℝ)/(32*(s j:ℝ)))) atTop (𝓝 (66*Real.sqrt (δ/8))) := by
    have H := hdlim.div ((tendsto_const_nhds (x:=(32:ℝ)) (f:=atTop)).mul hslim) (by norm_num)
    have eq : (fun j=>(d j:ℝ)/N j/(32*((s j:ℝ)/N j))) =ᶠ[atTop] (fun j=>(d j:ℝ)/(32*(s j:ℝ))) := by
      filter_upwards [hNnz,hsInf.eventually (eventually_gt_atTop 0)] with j h0 hs0
      have H0 : (N j:ℝ)≠0 := by exact_mod_cast h0.ne'
      have HS : (s j:ℝ)≠0 := by exact_mod_cast hs0.ne'
      field_simp
    have H' := H.congr' eq
    convert (tendsto_const_nhds (x:=(66:ℝ)) (f:=atTop)).mul H'.sqrt using 1; norm_num
  have hlim : L^2≤66*Real.sqrt (δ/8) := by
    apply ge_of_tendsto hratio
    filter_upwards [hgap,hsInf.eventually hbelow,hyInf.eventually hbelow,hdInf.eventually (eventually_gt_atTop 0)] with j hgap hslo hylo hd
    have hprod := two_scale hu (N:=N j) (s:=s j) (d:=d j) (by dsimp [s]; omega) hd (by dsimp [d]; omega) hgap
    have hg : 0<s j := by omega
    have hyn : 0<y j := by dsimp [y]; omega
    have ha : L*(Real.sqrt (s j))≤(F A B (s j):ℝ) := (le_div_iff₀ (Real.sqrt_pos_of_pos (by exact_mod_cast hg))).mp hslo.le
    have hb : L*(Real.sqrt (y j))≤(F A B (y j):ℝ) := (le_div_iff₀ (Real.sqrt_pos_of_pos (by exact_mod_cast hyn))).mp hylo.le
    exact normalized_two (by exact_mod_cast hg) (by exact_mod_cast hd) hL.le ha (by simpa [y] using hb) (by exact_mod_cast hprod)
  have hcompare : 66*Real.sqrt (δ/8)≤25*Real.sqrt δ := by
    have hh:=Real.sq_sqrt (show 0≤δ/8 by positivity); have hh':=Real.sq_sqrt hδ
    nlinarith [Real.sqrt_nonneg (δ/8),Real.sqrt_nonneg δ]
  nlinarith [mul_self_lt_mul_self hroot hLg]

end UniqueSums.Extremal
