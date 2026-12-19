module

public import AdderBounds.Local

@[expose] public section

/-! # Two-bit parity loss by a decreasing derivative ratio -/

noncomputable section
open Real Set
namespace AdderBounds.Residual
open Spin
def deficit (x : ℝ) := log 2-E x
def out (P Q : Law Letter) (g : Letter → Letter → Fin 3) :=
  ((P.prod Q).push (fun x => g x.1 x.2)).entropy

private theorem ratio {f f' g g' : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hf : ContinuousOn f (Icc 0 y)) (hg : ContinuousOn g (Icc 0 y))
    (f0 : f 0 = 0) (g0 : g 0 = 0) (h0 : 0 ≤ g x)
    (df : ∀ t ∈ Ioo 0 y, HasDerivAt f (f' t) t)
    (dg : ∀ t ∈ Ioo 0 y, HasDerivAt g (g' t) t)
    (dp : ∀ t ∈ Ioo 0 y, 0 < g' t)
    (anti : ∀ a b, 0 < a → a ≤ b → b < y → f' b*g' a ≤ f' a*g' b) :
    f y*g x ≤ f x*g y := by
  rcases hx.eq_or_lt with he|hx
  · simp [←he,f0,g0]
  have sub : Icc 0 x ⊆ Icc 0 y := Icc_subset_Icc_right h
  have sub' : Ioo 0 x ⊆ Ioo 0 y := Ioo_subset_Ioo_right h
  obtain ⟨p,hp,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hx
    (hf.mono sub) (fun t ht => df t (sub' ht)) g g' (hg.mono sub) (fun t ht => dg t (sub' ht))
  rw [f0,g0,sub_zero,sub_zero] at e
  have gp := dp p (sub' hp)
  let m := f' p/g' p
  have ex : f x = m*g x := by unfold m; field_simp;linarith
  have sub'' : Icc x y ⊆ Icc 0 y := Icc_subset_Icc_left hx.le
  have dec : f y - m*g y ≤ f x - m*g x := by
    refine decreasing (f:=fun t => f t - m*g t) h
      ((hf.mono sub'').sub (continuousOn_const.mul (hg.mono sub''))) ?_
    intro t ht ht'
    have hy : t ∈ Ioo 0 y := ⟨hx.trans ht,ht'⟩
    refine ⟨_,(df t hy).sub ((dg t hy).const_mul m),?_⟩
    rw [sub_nonpos]
    unfold m
    field_simp
    exact anti p t hp.1 (hp.2.trans ht).le ht'
  rw [ex,sub_self] at dec
  rw [ex]
  linarith only [mul_le_mul_of_nonneg_right (sub_nonpos.mp dec) h0]

private theorem scale_L {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : y*L (b*y)*L a ≤ y*L (a*y)*L b := by
  have ht (t : ℝ) (h : t ∈ Icc 0 b) : |t| < 1 ∧ |t*y| < 1 := by
    rw [abs_of_nonneg h.1,abs_of_nonneg (mul_nonneg h.1 hy)]
    exact ⟨h.2.trans_lt hb,(mul_le_of_le_one_right h.1 hy').trans_lt (h.2.trans_lt hb)⟩
  have df (t : ℝ) (h : t ∈ Icc 0 b) : HasDerivAt (fun z => y*L (z*y)) (y^2/(1-(t*y)^2)) t := by
    refine (((L_deriv (ht t h).2).comp t ((hasDerivAt_id' t).mul_const y)).const_mul y).congr_deriv ?_
    ring
  have dg (t : ℝ) (h : t ∈ Icc 0 b) := L_deriv (ht t h).1
  refine ratio (f:=fun z => y*L (z*y)) (g:=L)
    (f':=fun z => y^2/(1-(z*y)^2)) (g':=fun z => 1/(1-z^2)) ha.le hab
    (fun t h => (df t h).continuousAt.continuousWithinAt)
    (fun t h => (dg t h).continuousAt.continuousWithinAt)
    (by simp) L_zero (ha.le.trans (le_L ha.le (hab.trans_lt hb)))
    (fun t h => df t (Ioo_subset_Icc_self h)) (fun t h => dg t (Ioo_subset_Icc_self h))
    (fun t h => one_div_pos.mpr (gap (ht t (Ioo_subset_Icc_self h)).1)) ?_
  intro s t hs hst htb
  obtain ⟨s₁,s₂⟩ := ht s ⟨hs.le,hst.trans htb.le⟩
  obtain ⟨t₁,t₂⟩ := ht t ⟨hs.le.trans hst,htb.le⟩
  have h₁ := gap s₁
  have h₂ := gap s₂
  have h₃ := gap t₁
  have h₄ := gap t₂
  field_simp
  rw [div_le_div_iff₀ (by rw [mul_comm,← mul_pow]; exact h₄) (by rw [mul_comm,←mul_pow]; exact h₂)]
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg y)
    (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hst 2))) (closed_gap (by rwa [abs_of_nonneg hy] : |y| ≤ 1))]

private theorem product_nonneg {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : deficit x * deficit y ≤ deficit (x*y)*log 2 := by
  have h' : deficit (1*y)*deficit x ≤ deficit (x*y)*deficit 1 := by
    refine ratio (f:=fun t => deficit (t*y)) (g:=deficit)
      (f':=fun t => y*L (t*y)) (g':=L) hx hx' (by unfold deficit;fun_prop)
      (by unfold deficit;fun_prop) (by simp [deficit]) (by simp [deficit])
      (sub_nonneg.mpr binEntropy_le_log_two) ?_ ?_ ?_ (fun _ _ ha h b => scale_L ha h b hy hy')
    · intro t ht
      have h : |t*y| < 1 := by
        rw [abs_of_nonneg (mul_nonneg ht.1.le hy)]
        exact (mul_le_of_le_one_right ht.1.le hy').trans_lt ht.2
      refine (((E_deriv h).comp t ((hasDerivAt_id' t).mul_const y)).const_sub (log 2)).congr_deriv ?_
      ring
    · intro t ht
      have h : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
      exact ((E_deriv h).const_sub (log 2)).congr_deriv (by ring)
    · exact fun t ht => ht.1.trans_le (le_L ht.1.le ht.2)
  rw [one_mul,mul_comm (deficit y),show deficit 1=log 2 by simp [deficit]] at h'
  exact h'

theorem product {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    deficit x * deficit y ≤ deficit (x*y)*log 2 := by
  simpa only [deficit,←abs_mul,E_abs] using product_nonneg (abs_nonneg _) hx (abs_nonneg _) hy

theorem exact_cost (P Q : Law Letter) :
    (out P Q plus + out P Q minus)*log 2 =
      E (spin P) + E (spin Q) + E (spin P * spin Q) := by
  have ht : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hp := mass_total P
  have hq := mass_total Q
  have h : (P.p 0+P.p 1)*(Q.p 0+Q.p 1)=1 := by rw [hp,hq,mul_one]
  have e : (1-spin P*spin Q)/2 = P.p 0*Q.p 1 + P.p 1*Q.p 0 := by unfold spin; linarith only [h]
  have e' : 1 - (P.p 0*Q.p 1 + P.p 1*Q.p 0) = P.p 0*Q.p 0 + P.p 1*Q.p 1 := by linarith only [h]
  rw [←bits P, ←bits Q, ←add_mul, ←Law.entropy_prod, E,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,e,e']
  norm_num [Law.entropy,Law.mean,Law.prod,Law.push,out,Fin.sum_univ_three,
    Fintype.sum_prod_type,Fin.sum_univ_two,negMulLog,logb,
    show plus 0 0 = 0 by decide,show plus 0 1 = 1 by decide,
    show plus 1 0 = 1 by decide,show plus 1 1 = 2 by decide,
    show minus 0 0 = 1 by decide,show minus 0 1 = 0 by decide,
    show minus 1 0 = 2 by decide,show minus 1 1 = 1 by decide]
  field_simp
  ring

theorem parity (P Q : Law Letter) :
    (out P Q plus + out P Q minus)/2 ≤ P.entropy + Q.entropy - P.entropy*Q.entropy/2 := by
  have h := product (spin_mem P) (spin_mem Q)
  unfold deficit at h
  rw [←bits P,←bits Q] at h
  have e := exact_cost P Q
  rw [←bits P,←bits Q] at e
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (log_pos (by norm_num : (1:ℝ)<2)))).mp
  linarith only [h,congrArg (fun t => t*log 2) e]
end AdderBounds.Residual
