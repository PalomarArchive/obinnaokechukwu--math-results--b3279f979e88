module
public import Patience.PrimitiveRatesParameters
/-! # Binary column ranges and their quantitative tails -/
@[expose] public section
namespace Patience.Primitive.Rates
open Filter Real
open scoped Topology
noncomputable section

theorem quarter_fourth (h : ℕ) : (quarter h)^4=(h:ℝ) := by
  rw [show 4=2*2 by decide,pow_mul,quarter,Real.sq_sqrt (sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg h)]

private theorem binary_moment {h d : ℕ} (hh : Room h) (hd : 0<d) (hT : d≤turns h) :
    exp 1/sqrt ((1/2:ℝ)*bases h d) ≤ 1/(10*quarter h) := by
  have hp : (0:ℝ)<h := by exact_mod_cast (by have := hh.large; omega : 0<h)
  have hs : 0<sqrt (h:ℝ) := sqrt_pos.mpr hp
  have hQ : 0<quarter h := sqrt_pos.mpr hs
  obtain ⟨hl,hm⟩ := bases_lower hh hd hT
  have hm' : (h:ℝ) ≤ 131072*(d:ℝ)*(bases h d:ℝ) := by exact_mod_cast hm
  have ht' : (d:ℝ) ≤ turns h := by exact_mod_cast hT
  have hd' : 2^30*(d:ℝ)≤sqrt h := (by linarith [hh.space] : _)
  have H : 8192*sqrt (h:ℝ) ≤ (bases h d:ℝ) := by
    apply le_of_mul_le_mul_left (a:=sqrt (h:ℝ)) _ hs
    have hsq := sq_sqrt hp.le
    have htrans := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (bases h d) : (0:ℝ)≤_)
    nlinarith only [hm',hsq,htrans]
  have hQsq : (quarter h)^2 = sqrt h := sq_sqrt hs.le
  have hsqr : 30*quarter h ≤ sqrt ((1/2:ℝ)*bases h d) := le_sqrt_of_sq_le (by nlinarith only [H,hQsq,hs.le])
  have hspos : 0<sqrt ((1/2:ℝ)*bases h d) := (mul_pos (by norm_num : (0:ℝ)<30) hQ).trans_le hsqr
  apply (div_le_div_iff₀ hspos (by positivity : 0<10*quarter h)).2
  nlinarith only [hsqr,mul_le_mul_of_nonneg_right exp_one_lt_three.le hQ.le]

theorem small_binary {h d p : ℕ} (hh : Room h) (hd : 0<d) (hT : d≤turns h)
    (hp : 2≤p) (hsmall : (p:ℝ)≤quarter h) :
    (1/(p:ℝ)+exp 1/sqrt ((1/2:ℝ)*bases h d))^d ≤ ((11/10:ℝ)/p)^d := by
  have hp' : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have he := binary_moment hh hd hT
  have hratio : 1/(10*quarter h) ≤ 1/(10*(p:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  apply pow_le_pow_left₀ (by positivity)
  calc _ ≤ 1/(p:ℝ)+1/(10*(p:ℝ)) := add_le_add_right (he.trans hratio) _
       _ = _ := by field_simp; ring

theorem remaining_binary {h d p : ℕ} (hh : Room h) (hd : 65≤d) (hT : d≤turns h)
    (hlarge : quarter h ≤ (p:ℝ)) :
    (1/(p:ℝ)+exp 1/sqrt ((1/2:ℝ)*bases h d))^d ≤ (2/quarter h)^65 := by
  have hq : (2:ℝ) ≤ quarter h := (by norm_num : (2:ℝ)≤2^65).trans hh.fourth
  have hQ : 0<quarter h := by linarith
  have hp' : (0:ℝ)<p := hQ.trans_le hlarge
  have he := binary_moment hh (by omega : 0<d) hT
  have hi := one_div_le_one_div_of_le hQ hlarge
  have hmod := one_div_le_one_div_of_le hQ (by linarith : quarter h ≤ 10*quarter h)
  refine (pow_le_pow_left₀ (by positivity) (b:=2/quarter h) ?_ d).trans ?_
  · rw [show 2/quarter h=1/quarter h+1/quarter h by ring]
    exact add_le_add hi (he.trans hmod)
  · exact pow_le_pow_of_le_one (by positivity) ((div_le_one hQ).2 hq) hd

theorem remaining_decay {h : ℕ} (hh : Room h) : (2/quarter h)^65 ≤ ((h:ℝ)⁻¹)^16 := by
  have hq : 0<quarter h := lt_of_lt_of_le (by norm_num) hh.fourth
  calc
    (2/quarter h)^65=(2:ℝ)^65/(quarter h)^65 := div_pow ..
    _ ≤ quarter h/(quarter h)^65 := div_le_div_of_nonneg_right hh.fourth (by positivity)
    _ = _ := by rw [←quarter_fourth h,inv_pow]; field_simp

theorem large_binary {h d p : ℕ} (hh : Room h) (hd : 65≤d) (hT : d≤turns h)
    (hp : h^6<p) : (1/(p:ℝ)+exp 1/sqrt ((1/2:ℝ)*bases h d))^d ≤ ((h:ℝ)⁻¹)^15 := by
  have hq : 1≤quarter h := (by norm_num : (1:ℝ)≤2^65).trans hh.fourth
  have hh' : (1:ℝ)≤h := by exact_mod_cast (by have := hh.large; omega : 1≤h)
  have hc : quarter h ≤ (h:ℝ) := by
    rw [← quarter_fourth h]; simpa using (pow_le_pow_right₀ hq (show 1≤4 by decide))
  have hp' : (h:ℝ)^6 < p := by exact_mod_cast hp
  have hc' : (h:ℝ)≤(h:ℝ)^6 := by simpa using (pow_le_pow_right₀ hh' (show 1≤6 by decide))
  refine ((remaining_binary hh hd hT (hc.trans (hc'.trans hp'.le))).trans (remaining_decay hh)).trans ?_
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hh') (by decide)

theorem remaining_total {h : ℕ} (hh : Room h) :
    (h:ℝ)^6*(turns h:ℝ)*(2/quarter h)^65 ≤ ((h:ℝ)⁻¹)^9 := by
  have hh' : (1:ℝ)≤h := by exact_mod_cast (by have := hh.large; omega : 1≤h)
  have hsq : sqrt (h:ℝ) ≤ (h:ℝ) := (sqrt_le_sqrt (by nlinarith : (h:ℝ)≤(h:ℝ)^2)).trans (by rw [sqrt_sq (Nat.cast_nonneg h)])
  have ht : (turns h:ℝ)≤h := by linarith [hh.space, Nat.cast_nonneg (turns h) (α:=ℝ)]
  calc _ ≤ (h:ℝ)^6*(h:ℝ)*((h:ℝ)⁻¹)^16 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) (remaining_decay hh) _ (by positivity)
          unfold quarter; positivity
       _ = _ := by
         have h0 : (h:ℝ)≠0 := by linarith
         field_simp

theorem remaining_total_tendsto :
    Tendsto (fun h : ℕ => (h:ℝ)^6*(turns h:ℝ)*(2/quarter h)^65) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun h => by unfold quarter; positivity)
    (eventually_room.mono fun h hh => remaining_total hh)
  simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 9

end
end Patience.Primitive.Rates
end
