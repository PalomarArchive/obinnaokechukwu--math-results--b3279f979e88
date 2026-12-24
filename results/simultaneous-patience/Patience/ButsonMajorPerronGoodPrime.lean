module
public import Patience.ButsonMajorPerronBadPhase
public import Patience.ButsonAnalyticSaddleRange

/-! # The actual good prime cosine mass from integer phase-window counting -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Chebyshev Topology
noncomputable section

private theorem perron_good_phase_cos {e τ : ℝ} {n : ℕ}
    (he : 0≤e) (h : ¬perronBadPhase τ e n) :
    (2/π^2)*e^2 ≤ 1-cos (τ*log (n:ℝ)) := by
  let x := τ*log (n:ℝ)
  let q := x/(2*π)+1/2
  let k := ⌊q⌋
  let v := x-(k:ℝ)*(2*π)
  have hπ : 0<2*π := by positivity
  have hk := Int.floor_le q
  have hk' := Int.lt_floor_add_one q
  have heq : x = (q-1/2)*(2*π) := by
    unfold q
    rw [add_sub_cancel_right,div_mul_cancel₀ _ hπ.ne']
  have hv₁ : -π≤v := by
    unfold v
    rw [heq,← sub_mul]
    have ht : (-1/2:ℝ)≤q-1/2-(k:ℝ) := by dsimp [k]; linarith
    have hm := mul_le_mul_of_nonneg_right ht hπ.le
    linarith only [hm,show (-1/2:ℝ)*(2*π)= -π by ring]
  have hv₂ : v≤π := by
    unfold v
    rw [heq,← sub_mul]
    have ht : q-1/2-(k:ℝ)≤(1/2:ℝ) := by dsimp [k]; linarith
    have hm := mul_le_mul_of_nonneg_right ht hπ.le
    linarith only [hm,show (1/2:ℝ)*(2*π)=π by ring]
  have hvg : e < |v| := lt_of_not_ge (fun hh => h ⟨k,hh⟩)
  have hc : cos v = cos x := by
    rw [← cos_add_int_mul_two_pi v k]
    congr 1
    unfold v
    ring
  calc
    _ ≤ (2/π^2)*v^2 := by
      exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ he hvg.le 2) (by positivity)
    _ ≤ _ := by
      have hcos := cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hv₁,hv₂⟩)
      rw [hc] at hcos
      linarith

private theorem perron_bad_count_small {c : ℝ} (hc : 0<c) :
    ∀ᶠ y : ℝ in atTop, ∀ τ : ℝ, (log y)⁻¹≤τ → τ≤√y →
      (((range (⌊y⌋₊+1)).filter (fun n => 0<n ∧ perronBadPhase τ ((log y)^3)⁻¹ n)).card:ℝ)
        ≤ c*y/log y := by
  have h1 := tendsto_log_atTop.eventually_ge_atTop (max 1 (18/c))
  have h2 := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound
    (c:=c/3) (by positivity)
  have h3 := isLittleO_log_id_atTop.bound (c:=c/6) (by positivity)
  filter_upwards [h1,h2,h3,eventually_ge_atTop (2:ℝ)] with y hL hSq hSmall hy τ ht hτ
  let L := log y
  let e := (L^3)⁻¹
  have hL₁ : 1≤L := (le_max_left _ _).trans hL
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  have hy₀ : 0<y := by linarith
  have ht₀ : 0<τ := (inv_pos.mpr hL₀).trans_le ht
  have he : 0≤e := by unfold e; positivity
  have he₁ : e≤1 := (inv_le_one₀ (pow_pos hL₀ _)).mpr (one_le_pow₀ hL₁)
  have hInv : τ⁻¹≤L := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hL₀) ht
  have hLbig : 18/c≤L := (le_max_right _ _).trans hL
  have h6 : 6/L ≤ c/3 := by
    apply (div_le_iff₀ hL₀).mpr
    have h := (div_le_iff₀ hc).mp hLbig
    linarith
  have hSq' : L^2≤(c/3)*√y := by
    simpa only [Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg (sq_nonneg L),← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg y),L] using hSq
  have hSmall' : L≤(c/6)*y := by
    simpa only [Real.norm_eq_abs,abs_of_pos hL₀,abs_of_pos hy₀,id,L] using hSmall
  have hR :=
    perronBadIntegers_card (y:=y) (τ:=τ) (e:=e) (by linarith) ht₀ he he₁
  refine hR.trans ?_
  calc
    _ = (2*e*y*L + 4*e*y*τ⁻¹) + τ*L+2 := by
      unfold L
      field_simp
      ring
    _ ≤ (2*e*y*L + 4*e*y*L) + √y*L+2 :=
      by linarith only [mul_le_mul_of_nonneg_left hInv (by positivity : 0≤4*e*y),
        mul_le_mul_of_nonneg_right hτ hL₀.le]
    _ = 6*y/L^2 + √y*L+2 := by unfold e; field_simp; ring
    _ ≤ (c/3)*y/L+(c/3)*y/L+(c/3)*y/L := by
      have h₁ : 6*y/L^2≤(c/3)*y/L := by
        have h := mul_le_mul_of_nonneg_right h6 (div_nonneg hy₀.le hL₀.le)
        convert h using 1 <;> ring
      have h₂ : √y*L≤(c/3)*y/L := by
        apply (le_div_iff₀ hL₀).mpr
        calc
          _ = √y*L^2 := by ring
          _ ≤ √y*((c/3)*√y) := mul_le_mul_of_nonneg_left hSq' (sqrt_nonneg _)
          _ = (c/3)*(√y)^2 := by ring
          _ = _ := by rw [sq_sqrt hy₀.le]
      have h₃ : 2≤(c/3)*y/L := by
        apply (le_div_iff₀ hL₀).mpr
        linarith
      linarith
    _ = _ := by ring

/-- Uniform lower bound for the actual prime cosine mass at all
restricted long frequencies, including the edge 1/log y. -/
theorem smoothPerronPrimeCosineMass_restricted :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ y : ℝ in atTop, ∀ a τ : ℝ,
      0<a → (log y)⁻¹≤|τ| → |τ|≤√y →
      c*y^(1-a)/(log y)^7 ≤ smoothPerronPrimeCosineMass y a τ := by
  let C := log (2:ℝ)/2
  have hC : 0<C := by unfold C; positivity
  refine ⟨C/π^2,by positivity,?_⟩
  filter_upwards [saddleTheta_lower_eventually,perron_bad_count_small (show 0<C/2 by positivity),
    tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (2:ℝ)]
    with y hCheb hBad hlog hy a τ ha ht hT
  let L := log y
  let e := (L^3)⁻¹
  have hL : 0<L := by dsimp [L]; linarith
  have hY : 0<y := by linarith
  have he : 0≤e := by unfold e; positivity
  let P := saddlePrimes y
  let B := P.filter (perronBadPhase |τ| e)
  let G := P.filter (fun n => ¬perronBadPhase |τ| e n)
  have hP : C*y/L ≤ (P.card:ℝ) := by
    apply (div_le_iff₀ hL).mpr
    refine hCheb.trans ?_
    rw [saddle_theta_eq]
    change (∑ p ∈ P, log (p:ℝ)) ≤ _
    calc
      _ ≤ ∑ _p ∈ P, L := Finset.sum_le_sum (fun p hp =>
        log_le_log (by exact_mod_cast (mem_saddlePrimes.mp hp).1.pos) (mem_saddlePrimes.mp hp).2)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hB : (B.card:ℝ) ≤ (C/2)*y/L := by
    refine le_trans ?_ (hBad |τ| ht hT)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨hp,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr,hpy⟩ := mem_saddlePrimes.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_floor_iff hY.le).mpr hpy)),hpr.pos,hbad⟩
  have hsplit : (B.card:ℝ)+(G.card:ℝ) = (P.card:ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=P) (perronBadPhase |τ| e)
  have hG : (C/2)*y/L≤(G.card:ℝ) := by
    linarith only [hP,hB,hsplit,show (C/2)*y/L+(C/2)*y/L=C*y/L by ring]
  have hshift (p : ℕ) : cos (τ*log (p:ℝ))=cos (|τ| * log (p:ℝ)) := by
    by_cases hn : 0≤τ
    · rw [abs_of_nonneg hn]
    · rw [abs_of_neg (lt_of_not_ge hn),neg_mul,cos_neg]
  let K := (2/π^2)*e^2*y^(-a)
  have hK : 0≤K := by unfold K; positivity
  have hg : G⊆P := Finset.filter_subset _ _
  calc
    _ = ((C/2)*y/L)*K := by
      unfold K e L
      have hpw : y^(1-a)=y*y^(-a) := by
        rw [show 1-a=1+(-a) by ring,rpow_add hY,rpow_one]
      rw [hpw]
      field_simp
    _ ≤ (G.card:ℝ)*K := mul_le_mul_of_nonneg_right hG hK
    _ = ∑ _p ∈ G, K := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ G, (1-cos (τ*log (p:ℝ)))*(p:ℝ)^(-a) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hP,hgood⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr,hpy⟩ := mem_saddlePrimes.mp hP
      have hcos := perron_good_phase_cos he hgood
      rw [← hshift p] at hcos
      refine mul_le_mul hcos ?_ (rpow_nonneg hY.le _) (sub_nonneg.mpr (cos_le_one _))
      exact rpow_le_rpow_of_nonpos (by exact_mod_cast hpr.pos) hpy (neg_nonpos.mpr ha.le)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hg (fun p _ _ =>
      mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity))

end
end Patience.Sharp
