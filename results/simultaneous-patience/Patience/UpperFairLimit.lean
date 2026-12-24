module
public import Patience.UpperFairExtrema
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper root scale for fair games -/
open Filter
open scoped ENNReal Topology
namespace Patience.Fair

private theorem root_envelope {s q : ℕ} (hq : 0 < q) {Z : ℝ≥0∞}
    (hZ : Z ≤ ENNReal.ofReal (Real.sqrt (((s:ℝ)+1)^3*((q:ℝ)*Real.sqrt s)^s))) :
    let N := s+1
    Z.toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q := by
  let N := s+1
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_pos s
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hsr : Real.sqrt s ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ s)
  have hb : 1 ≤ (q:ℝ)*Real.sqrt N := one_le_mul_of_one_le_of_one_le hq1 (Real.one_le_sqrt.mpr hN1)
  have hpow : ((q:ℝ)*Real.sqrt s)^s ≤ ((q:ℝ)*Real.sqrt N)^N :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsr (by positivity)) s).trans
      (pow_le_pow_right₀ hb (Nat.le_succ s))
  have hr : Z.toReal ≤ Real.sqrt ((N:ℝ)^3*((q:ℝ)*Real.sqrt N)^N) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
    apply h.trans (Real.sqrt_le_sqrt _)
    rw [show (s:ℝ)+1=N by simp [N]]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have h := Real.rpow_le_rpow ENNReal.toReal_nonneg hr (by positivity : 0 ≤ 1/(N:ℝ))
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_natCast (N:ℝ) 3,←Real.rpow_mul hN.le,
    ←Real.rpow_natCast ((q:ℝ)*Real.sqrt N) N,←Real.rpow_mul (by positivity)] at h
  have hhalf : (N:ℝ)*(1/2*(1/(N:ℝ)))=1/2 := by field_simp
  have hthree : (3:ℝ)*(1/2*(1/(N:ℝ)))=3/(2*N) := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [hhalf,hthree,Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),←Real.sqrt_eq_rpow] at h
  have hf : (Real.sqrt (N:ℝ))^(1/(2:ℝ)) = (N:ℝ)^(1/(4:ℝ)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN.le]; norm_num
  change Z.toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hN _)).mpr
  rw [hf,←mul_assoc] at h; exact h

/-- Both actual fair extrema have the same upper envelope for all positive orders. -/
public theorem fair_root_envelope {q N : ℕ} (hq : 0<q) (hn : 0<N) :
    (F q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q ∧
    (R q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨root_envelope hq (fair_extrema_le_sqrt (n := s) hq).1,root_envelope hq (fair_extrema_le_sqrt (n := s) hq).2⟩

/-- The upper half of the fixed-q fair theorem, including fair roundedness. -/
public theorem fair_root_limsup_le {q : ℕ} (hq : 0<q) :
    limsup (fun n : ℕ => (F q n).toReal^(1/(n:ℝ))/(n:ℝ)^(1/(4:ℝ))) atTop ≤ Real.sqrt q ∧
    limsup (fun n : ℕ => (R q n).toReal^(1/(n:ℝ))/(n:ℝ)^(1/(4:ℝ))) atTop ≤ Real.sqrt q := by
  let g (n : ℕ) := (n:ℝ)^(3/(2*(n:ℝ)))*Real.sqrt q
  have ht : Tendsto g atTop (𝓝 (Real.sqrt q)) := by
    have h := ((tendsto_rpow_div_mul_add 3 2 0 (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (Real.sqrt q)
    simpa [g,Function.comp_def] using h
  have hlim (z : ℕ → ℝ≥0∞) (hi : ∀ n,0<n → (z n).toReal^(1/(n:ℝ))/(n:ℝ)^(1/(4:ℝ)) ≤ g n) :
      limsup (fun n : ℕ => (z n).toReal^(1/(n:ℝ))/(n:ℝ)^(1/(4:ℝ))) atTop ≤ Real.sqrt q := by
    let f (n : ℕ) := (z n).toReal^(1/(n:ℝ))/(n:ℝ)^(1/(4:ℝ))
    have hl : ∀ᶠ n in atTop, f n ≤ g n := (eventually_ge_atTop 1).mono (fun n hn => hi n hn)
    have hpos : ∀ n, 0 ≤ f n := fun n => by unfold f; positivity
    have hlt (a : ℝ) (ha : Real.sqrt q<a) : ∀ᶠ n in atTop,f n<a :=
      (hl.and (ht.eventually_lt_const ha)).mono fun _ h => h.1.trans_lt h.2
    exact (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hpos))
      (isBoundedUnder_of_eventually_le ((hlt _ (lt_add_one _)).mono fun _ h => h.le))).2 hlt
  exact ⟨hlim (F q) (fun _ hn => (fair_root_envelope hq hn).1),hlim (R q) (fun _ hn => (fair_root_envelope hq hn).2)⟩

end Patience.Fair
