module
public import Patience.TourLowerExtrema
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Loss from fitting the tour under a square-root dimension budget -/
open Filter Real
open scoped Topology
namespace Patience.TourLimit
noncomputable section

/-- Use two fewer than the integer square root to cover pins and border. -/
@[expose] public def room (n : ℕ) := n.sqrt-2

public theorem tendsto_room : Tendsto room atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop ((k+2)^2)] with n hn
  have := Nat.le_sqrt'.mpr hn
  dsimp [room]; omega

public theorem room_bounds {n : ℕ} (hn : 16 ≤ n) :
    0 < room n ∧ (room n)^2+room n+3 ≤ n ∧
    (room n:ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ (room n:ℝ)+3 := by
  have hb : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have he : room n + 2 = n.sqrt := by dsimp [room]; omega
  have h1 := Nat.sqrt_le' n
  have h2 := Nat.lt_succ_sqrt' n
  rw [← he] at h1 h2
  have h1' : (((room n:ℝ)+2))^2 ≤ (n:ℝ) := by exact_mod_cast h1
  have h2' : (n:ℝ) < (((room n:ℝ)+2)+1)^2 := by exact_mod_cast h2
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨by omega,by nlinarith,?_,?_⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (room n)])
  · exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)

@[expose] public def err (C x : ℝ) := 5/x + (4*C)/(Real.log x)^2

/-- The error and the error times the log of the base both vanish, which is
why a relative gap of order log⁻² suffices for the sharp root limit. -/
public theorem err_tendsto (C : ℝ) : Tendsto (err C) atTop (𝓝 0) := by
  change Tendsto (fun x : ℝ => 5/x + 4*C/(Real.log x)^2) atTop (𝓝 0)
  have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 5
  have h2 := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_log_atTop).pow 2).const_mul (4*C)
  simpa only [div_eq_mul_inv,inv_pow,Function.comp_def,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] using h1.add h2

public theorem err_log_tendsto (C : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x => err C x * Real.log (q*x)) atTop (𝓝 0) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 := hlog.const_mul 5
  have h2 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_log_atTop).const_mul (4*C)
  have h3 := (err_tendsto C).mul_const (Real.log q)
  have h := (h3.add h1).add h2
  simp only [mul_zero,zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  simp only [Function.comp_apply,id_eq,err, Real.log_mul hq.ne' hx0.ne']
  field_simp
  ring

/-- Turn logarithmic order-density at the integer budget into a relative
error at the real target sqrt(n). -/
public theorem relative_gap {n r : ℕ} {C : ℝ} (hC : 0<C) (hn : 256≤n) (hr : r≤room n)
    (hgap : (room n:ℝ)-r ≤ C*(room n)/(Real.log (room n))^2) :
    let x := Real.sqrt n
    0 ≤ x-(r:ℝ) ∧ (x-r+2)/x ≤ err C x := by
  obtain ⟨hr0,_,hR1,hR2⟩ := room_bounds (show 16≤n by omega)
  let x := Real.sqrt n
  have hx16 : 16≤x := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hx0 : 0<x := by linarith
  have hR : (1:ℝ) < room n := by change x ≤ _ at hR2; linarith
  have hl := Real.log_pos hR
  have hlx := Real.log_pos (show 1<x by linarith)
  have hs : x ≤ (room n:ℝ)^2 := by change x ≤ _ at hR2; nlinarith
  have hlogs : Real.log x ≤ 2*Real.log (room n) := by
    have hh := Real.log_le_log hx0 hs
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have h1 : C*(room n)/(Real.log (room n))^2 ≤ 4*C*x/(Real.log x)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (C*x)*(Real.log x)^2 := by gcongr
         _ ≤ _ := by
           have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlx.le hlogs 2) (show 0≤C*x by positivity)
           nlinarith only [hh]
  have hxgap : x-(r:ℝ)+2 ≤ 5+4*C*x/(Real.log x)^2 := by
    change x ≤ _ at hR2; linarith [hgap.trans h1]
  have hr' : (r:ℝ) ≤ room n := by exact_mod_cast hr
  refine ⟨sub_nonneg.2 (hr'.trans hR1),?_⟩
  change _ ≤ err C x
  rw [div_le_iff₀ hx0]
  calc _ ≤ _ := hxgap
       _ = _ := by dsimp [err]; field_simp

end
end Patience.TourLimit
