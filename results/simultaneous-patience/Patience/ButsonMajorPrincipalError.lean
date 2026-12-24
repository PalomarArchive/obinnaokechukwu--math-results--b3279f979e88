module
public import Patience.ButsonMajorPrincipalAbsoluteMass
public import Patience.ButsonMajorPrincipalPrimitiveSum
public import Patience.ButsonMajorPerronScaledWave

/-! # Actual principal major arc estimate at degree one -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Absolute error propagation through the true signed divisor
operator. Both exact divisor filters can only decrease the genuine
nonnegative absolute mass. -/
theorem smoothMajorPrincipalPrimitiveSum_error (q : ℕ) (y a E : ℝ)
    (hE : 0≤E) (f g : ℕ→ℂ)
    (h : ∀ d∈q.divisors, ∀ e∈(q/d).divisors,
      ‖f (d*e)-g (d*e)‖≤E*((d*e:ℕ):ℝ)^(-a)) :
    ‖smoothMajorPrincipalPrimitiveSum q y f-smoothMajorPrincipalPrimitiveSum q y g‖ ≤
      E*smoothMajorPrincipalAbsoluteMass q a := by
  classical
  let s := q.divisors.filter (smoothDivisorAdmissible y)
  let t (d : ℕ) := (q/d).divisors.filter (smoothDivisorAdmissible y)
  let M (d : ℕ) : ℂ := (ArithmeticFunction.moebius (q/d):ℂ)/((q/d).totient:ℂ)
  let V (e : ℕ) : ℂ := (ArithmeticFunction.moebius e:ℂ)
  let F (d : ℕ) := M d*∑ e ∈ t d,V e*(f (d*e)-g (d*e))
  have he : smoothMajorPrincipalPrimitiveSum q y f-smoothMajorPrincipalPrimitiveSum q y g =
      ∑ d ∈ s,F d := by
    unfold smoothMajorPrincipalPrimitiveSum
    change (∑ d ∈ s,M d*∑ e∈t d,V e*f (d*e))-(∑ d∈s,M d*∑ e∈t d,V e*g (d*e))=_
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    unfold F
    rw [← mul_sub,← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  let m (d : ℕ) := |(ArithmeticFunction.moebius (q/d):ℝ)|/((q/d).totient:ℝ)
  let v (e : ℕ) := |(ArithmeticFunction.moebius e:ℝ)|
  let k (d e : ℕ) := ((d*e:ℕ):ℝ)^(-a)
  have hm (d : ℕ) : ‖M d‖=m d := by
    unfold M m
    rw [norm_div]
    have h₁ : ‖(ArithmeticFunction.moebius (q/d):ℂ)‖=|(ArithmeticFunction.moebius (q/d):ℝ)| := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    have h₂ : ‖((q/d).totient:ℂ)‖=((q/d).totient:ℝ) := Complex.norm_natCast _
    rw [h₁,h₂]
  have hv (e : ℕ) : ‖V e‖=v e := by
    unfold V v
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  have hNorm (d : ℕ) (hd : d∈s) : ‖F d‖≤E*(m d*∑ e∈(q/d).divisors,v e*k d e) := by
    unfold F
    rw [norm_mul,hm]
    have hm₀ : 0≤m d := by unfold m; positivity
    have hU :
        ‖∑ e∈t d,V e*(f (d*e)-g (d*e))‖≤E*∑ e∈(q/d).divisors,v e*k d e := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ e∈t d,E*(v e*k d e) := by
          apply Finset.sum_le_sum
          intro e he
          rw [norm_mul,hv]
          have hh := h d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1
          exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by unfold v k; ring)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ => by unfold v k; positivity)
    exact (mul_le_mul_of_nonneg_left hU hm₀).trans_eq (by ring)
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  unfold smoothMajorPrincipalAbsoluteMass
  change _ ≤ E*∑ d∈q.divisors,m d*∑ e∈(q/d).divisors,v e*k d e
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hNorm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by
      apply mul_nonneg hE
      apply mul_nonneg (by unfold m; positivity)
      exact Finset.sum_nonneg (fun _ _ => by unfold v k; positivity)))

/-- Drappeau–Shao Proposition 4.6(2), degree one, genuine principal
term in the required fixed-polylog major range. No nonprincipal
cancellation is included. Its actual error is Q^(-α+ε)/u for
total height Q=q(1+|δ|x), the literal Ψ, and the exact source model. -/
theorem smoothMajorSourcePrincipal_polylog_asymptotic {κ D : ℕ}
    (hκ : 4*(2*D+2)≤κ) (hκ₈ : 8≤κ) {d ε : ℝ}
    (hd : 0<d) (hd₁ : d≤1) (hε : 0<ε) (hε₁ : ε<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (x δ : ℝ) (q a : ℕ), (N:ℝ)^d≤x → x≤N → ∀ hq : q≠0, a.Coprime q →
        (q:ℝ)*(1+|δ| * x)≤(log (N:ℝ))^D →
        let y := saddleCutoff κ N
        let α := smoothSaddle x y
        haveI : NeZero q := ⟨hq⟩
        ‖smoothMajorSourcePrincipal x y δ q a-
          (friableCountReal x y:ℂ)*smoothMajorModel q α y (δ*x) (a:ZMod q)‖ ≤
          C*friableCountReal x y*((q:ℝ)*(1+|δ| * x))^(ε-α)*(log y/log x) := by
  obtain ⟨K,hK,hW⟩ := smoothCircleWave_polylog_scaled_asymptotic hκ hκ₈ hd hd₁ hε hε₁
  obtain ⟨P,hP,hA⟩ := smoothMajorPrincipalAbsoluteMass_le hε
  obtain ⟨b,hb,hα⟩ := smoothSaddle_polylog_window hκ₈ hd
  refine ⟨K*P,mul_pos hK hP,?_⟩
  filter_upwards [hW,hα,saddleCutoff_admissible (by omega : 0<κ),eventually_ge_atTop (2:ℕ)]
    with N hW hα hy hN x δ q a hx₁ hx₂ hq ha hQ
  let _ : NeZero q := ⟨hq⟩
  let y := saddleCutoff κ N
  let α := smoothSaddle x y
  let Q := 1+|δ| * x
  let F := friableCountReal x y
  let H := smoothArchWave α (δ*x)
  let U := log y/log x
  let E := K*F*Q^(ε-α)*U
  have hx : 1<x := (one_lt_rpow (by exact_mod_cast (show 1<N by omega)) hd).trans_le hx₁
  have hx₀ := zero_lt_one.trans hx
  have hq₀ : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hQ₁ : 1≤Q := le_add_of_nonneg_right (mul_nonneg (abs_nonneg δ) hx₀.le)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hF : 0≤F := by unfold F friableCountReal; positivity
  have hU : 0<U := div_pos (log_pos (by linarith [hy.1])) (log_pos hx)
  have hE : 0≤E := by unfold E; positivity
  have haq : α≤1 := (hα x hx₁ hx₂).2.trans hb.le
  have hQcut : Q≤(log (N:ℝ))^D := (le_mul_of_one_le_left hQ₀.le hq₁).trans hQ
  have hqcut : (q:ℝ)≤(log (N:ℝ))^D := (le_mul_of_one_le_right hq₀.le hQ₁).trans hQ
  let f (n : ℕ) := smoothCircleWave ⌊x/(n:ℝ)⌋₊ y ((n:ℝ)*δ)
  let g (n : ℕ) := (((n:ℝ)^(-α):ℝ):ℂ)*((F:ℂ)*H)
  have hfg (d : ℕ) (hd : d∈q.divisors) (e : ℕ) (he : e∈(q/d).divisors) :
      ‖f (d*e)-g (d*e)‖≤E*((d*e:ℕ):ℝ)^(-α) := by
    have hde : d*e∣q := by
      have h := Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors he)
      exact h.trans (by rw [mul_comm d, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)])
    have hn : 0<d*e := mul_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
    have hNq : ((d*e:ℕ):ℝ)≤(q:ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hde
    have hh := hW x δ (d*e) hx₁ hx₂ hn (hNq.trans hqcut) hQcut
    refine (le_of_eq ?_).trans (hh.trans_eq ?_)
    · congr 1
      unfold f g
      rw [Complex.ofReal_mul,mul_assoc]
    · unfold E
      ring
  have hActual := smoothMajorSourcePrincipal_eq_primitiveSum x y δ q a ha
  have hModel := smoothMajorPrimitiveSum_model q a α y ((F:ℂ)*H) ha
  change ‖smoothMajorSourcePrincipal x y δ q a-
    (F:ℂ)*smoothMajorModel q α y (δ*x) (a:ZMod q)‖ ≤_
  rw [hActual]
  have hm : (F:ℂ)*smoothMajorModel q α y (δ*x) (a:ZMod q)=
      smoothMajorPrincipalPrimitiveSum q y g := by
    rw [hModel]
    unfold smoothMajorModel H
    ring
  rw [hm]
  refine (smoothMajorPrincipalPrimitiveSum_error q y α E hE f g hfg).trans ?_
  calc
    _ ≤ E*(P*(q:ℝ)^(-α+ε)) := mul_le_mul_of_nonneg_left (hA q hq α haq) hE
    _ = _ := by
      change _ = K*P*F*((q:ℝ)*Q)^(ε-α)*U
      unfold E
      rw [mul_rpow hq₀.le hQ₀.le,show -α+ε=ε-α by ring]
      ring

end
end Patience.Sharp
