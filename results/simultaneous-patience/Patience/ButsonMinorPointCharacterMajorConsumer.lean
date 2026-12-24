module
public import Patience.ButsonMinorPointCharacterAssemble
public import Patience.ButsonMinorPointCharacterPolylog
public import Patience.ButsonMinorPointActualRatio

/-! # Fixed-polylogarithmic actual wave remainder from character contours

Packages the already-checked real-cutoff Abel, true friable-count
comparison, Perron truncation and literal character decomposition.
Only decay of the actual nonprincipal contour is an analytic premise.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Set
open scoped Topology
noncomputable section

private theorem friableCountReal_mono_left (y : ℝ) {x z : ℝ} (h : x≤z) :
    friableCountReal x y≤friableCountReal z y := by
  unfold friableCountReal
  exact_mod_cast Finset.card_le_card (show friables ⌊x⌋₊ y⊆friables ⌊z⌋₊ y from by
    intro n hn
    obtain ⟨ha,hb,hc⟩ := mem_friables_iff.mp hn
    exact mem_friables_iff.mpr ⟨ha.trans (Nat.floor_le_floor h),hb,hc⟩)

/-- At total height at most log(N)^H, an actual relative contour
bound of log(N)^(-A-3H) yields the relative source wave remainder
log(N)^(-A). Contours are genuine χ-contours at the local saddle and
fixed large height; there are no abstract replacement functions. -/
theorem smoothMajorWave_polylog_of_character_contour {κ A H : ℕ} (hκ : 8≤κ)
    (hHeight : 4*(A+3*H+1)≤κ) {K : ℝ} (hK : 0≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^(2*(A+3*H+1))
      (∀ (x : ℝ), (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^H →
        ∀ χ : DirichletCharacter ℂ m, χ≠1 →
          ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖ ≤
            K*friableCountReal x y/L^(A+3*H)) →
      ∀ (q a : ℕ) (δ : ℝ), 0<q → (q:ℝ)*(1+|δ| * (N:ℝ))≤L^H →
        ‖smoothCircleWave N y ((a:ℝ)/q+δ)-
          smoothMajorSourcePrincipal N y δ q a‖ ≤
            C*friableCountReal N y/L^A := by
  obtain ⟨D,hD,hP⟩ := smoothCharacterContour_polylog_count_error
    (A:= A+3*H) hκ (by omega) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  obtain ⟨R,hR,hRatio⟩ := minorTrueRatio_original_polylog_actual hκ
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window hκ (show (0:ℝ)<1/2 by norm_num)
  let J := 2*(A+2*H)
  let C := R+(2+2*π)*(K+D)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hNReal : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp hNReal
  have hJ := (isLittleO_log_rpow_rpow_atTop ((J+H:ℕ):ℝ)
    (show (0:ℝ)<1/2 by norm_num)).bound (c:=1) (by norm_num)
  filter_upwards [hP,hRatio,hWin,hL.eventually_ge_atTop 1,hNReal.eventually hJ,
    eventually_ge_atTop (2:ℕ)] with N hP hRatio hWin hL₁ hJ' hN
  dsimp only
  intro hContour q a δ hq hH
  let l := log (N:ℝ)
  let y := saddleCutoff κ N
  let T := l^(2*(A+3*H+1))
  let S := friableCountReal N y
  let α := smoothSaddle N y
  have hS : 0≤S := by unfold S friableCountReal; positivity
  have hl : 0<l := zero_lt_one.trans_le hL₁
  have hX₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hX : (0:ℝ)<N := zero_lt_one.trans hX₁
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq
  have hqB : (q:ℝ)≤l^H := (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity) : 1≤1+|δ| * (N:ℝ))).trans hH
  have hPhase : |δ| * (N:ℝ)≤l^H := by
    have h₀ : 0≤|δ| * (N:ℝ) := by positivity
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((le_mul_of_one_le_left (by positivity) hq₁).trans hH)
  have hPowJ : l^(J+H)≤(N:ℝ)^((1:ℝ)/2) := by
    change ‖l^((J+H:ℕ):ℝ)‖≤1*‖(N:ℝ)^((1:ℝ)/2)‖ at hJ'
    rw [rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl.le _),abs_of_nonneg (rpow_nonneg hX.le _),one_mul] at hJ'
    exact hJ'
  have hRootN : (N:ℝ)^((1:ℝ)/2)≤N :=
    (rpow_le_rpow_of_exponent_le hX₁.le (by norm_num)).trans_eq (rpow_one _)
  have hα : (1/2:ℝ)≤α := (hWin N hRootN le_rfl).1
  have hΨmono {x : ℝ} (hx : x≤N) : friableCountReal x y≤S := friableCountReal_mono_left y hx
  have hRational (x : ℝ) (hx₁ : (N:ℝ)^((1:ℝ)/2)≤x) (hx₂ : x≤N)
      (m : ℕ) (hm : 0<m) (hmq : (m:ℝ)≤l^H) (χ : DirichletCharacter ℂ m) (hχ : χ≠1) :
      ‖smoothMajorTwistedFriable x y 0 m χ‖ ≤ (K+D)*S/l^(A+3*H) := by
    let V := smoothCharacterContour x y (smoothSaddle x y) T χ
    let U := smoothMajorTwistedFriable x y 0 m χ
    have ha := hContour x hx₁ hx₂ m hm hmq χ hχ
    have he := hP x hx₁ hx₂ m χ
    change ‖V‖≤K*friableCountReal x y/l^(A+3*H) at ha
    change ‖V-U‖≤D*friableCountReal x y/l^(A+3*H) at he
    calc
      _ ≤ ‖V‖+‖V-U‖ := by simpa only [sub_sub_cancel,norm_sub_rev] using norm_sub_le V (V-U)
      _ ≤ K*friableCountReal x y/l^(A+3*H)+D*friableCountReal x y/l^(A+3*H) := add_le_add ha he
      _ = (K+D)*friableCountReal x y/l^(A+3*H) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hΨmono hx₂) (by positivity))
        (pow_nonneg hl.le _)
  have hCut (d : ℕ) (hd : d∈q.divisors.filter (smoothDivisorAdmissible y)) :
      (N:ℝ)^((1:ℝ)/2)≤(N:ℝ)/((d:ℝ)*l^J) := by
    have hdn := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hdc : (0:ℝ)<d := by exact_mod_cast hdn
    have hdq : (d:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
    apply (le_div_iff₀ (mul_pos hdc (pow_pos hl _))).mpr
    calc
      _ ≤ (N:ℝ)^((1:ℝ)/2)*l^(J+H) := by
        rw [pow_add,mul_comm (l^J) (l^H)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hdq.trans hqB) (pow_nonneg hl.le _)) (by positivity)
      _ ≤ (N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((1:ℝ)/2) :=
        mul_le_mul_of_nonneg_left hPowJ (by positivity)
      _ = N := by rw [← rpow_add hX,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one]
  have hStep (d : ℕ) (hd : d∈q.divisors.filter (smoothDivisorAdmissible y))
      (χ : DirichletCharacter ℂ (q/d)) (hχ : χ≠1) :
      ‖smoothMajorTwistedFriable ((N:ℝ)/d) y ((d:ℝ)*δ) (q/d) χ‖≤
        C*S/l^(A+2*H) := by
    let x : ℝ := (N:ℝ)/d
    let r : ℝ := (N:ℝ)/((d:ℝ)*l^J)
    have hdn := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hd₀ : (0:ℝ)<d := by exact_mod_cast hdn
    have hd₁ : (1:ℝ)≤d := by exact_mod_cast hdn
    have hr : 0<r := div_pos hX (by positivity)
    have hx : 0<x := div_pos hX hd₀
    have hxN : x≤N := div_le_self hX.le hd₁
    have hrx : r≤x := by
      unfold r x
      rw [← div_div]
      exact div_le_self (by positivity) (one_le_pow₀ hL₁)
    have hm : 0<q/d := Nat.div_pos
      (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)) hdn
    have hmq : ((q/d:ℕ):ℝ)≤l^H := (show ((q/d:ℕ):ℝ)≤q by exact_mod_cast Nat.div_le_self q d).trans hqB
    let B := (K+D)*S/l^(A+3*H)
    have hBr (t : ℝ) (ht : t∈Icc r x) :
        ‖smoothMajorTwistedFriable t y 0 (q/d) χ‖≤B :=
      hRational t ((hCut d hd).trans ht.1) (ht.2.trans hxN) _ hm hmq χ hχ
    have hab := smoothMajorTwistedFriable_signed_bound (δ:= (d:ℝ)*δ) χ hr.le hrx hBr
    have hsmall : ‖smoothMajorTwistedFriable r y ((d:ℝ)*δ) (q/d) χ‖≤R*S/l^(A+2*H) := by
      have hR' := hRatio r hr (by simpa only [one_mul] using hrx.trans hxN)
      have hR'': friableCountReal r y≤R*S*(r/(N:ℝ))^α := by
        simpa only [S,y,α,friableCountReal,Nat.floor_natCast] using hR'
      have hre : r/(N:ℝ)≤(l^J)⁻¹ := by
        unfold r
        rw [div_div, mul_comm ((d:ℝ)*l^J) (N:ℝ),← div_div,div_self hX.ne',one_div]
        exact inv_anti₀ (pow_pos hl _) (le_mul_of_one_le_left (pow_nonneg hl.le _) hd₁)
      have h1 : r/(N:ℝ)≤1 := (div_le_one hX).mpr (hrx.trans hxN)
      have hpow : (r/(N:ℝ))^α≤(l^(A+2*H))⁻¹ := by
        have h50 : (0:ℝ)≤1/2 := by norm_num
        calc
          _ ≤ (r/(N:ℝ))^((1:ℝ)/2) :=
            rpow_le_rpow_of_exponent_ge (by positivity) h1 hα
          _ ≤ ((l^J)⁻¹)^((1:ℝ)/2) :=
            rpow_le_rpow (by positivity) hre h50
          _ = _ := by
            rw [← sqrt_eq_rpow, sqrt_inv,show l^J=(l^(A+2*H))^2 by unfold J; rw [← pow_mul,mul_comm 2],
              sqrt_sq (by positivity)]
      refine (smoothMajorTwistedFriable_norm_le_count χ).trans ((hR''.trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))).trans_eq ?_)
      rw [div_eq_mul_inv]
    have hPhaseLocal : |(d:ℝ)*δ| * (x-r)≤l^H := by
      rw [abs_mul,abs_of_pos hd₀]
      calc
        _ ≤ ((d:ℝ)*|δ|)*x := mul_le_mul_of_nonneg_left (by linarith [hr.le]) (by positivity)
        _ = |δ| * (N:ℝ) := by unfold x; field_simp
        _ ≤ _ := hPhase
    have hCoeff : 2+2*π*|(d:ℝ)*δ| * (x-r)≤(2+2*π)*l^H := by
      have hlPow : 1≤l^H := one_le_pow₀ hL₁
      nlinarith [mul_le_mul_of_nonneg_left hPhaseLocal (show 0≤2*π by positivity)]
    have hB₀ : 0≤B := by unfold B; positivity
    refine hab.trans ((add_le_add hsmall (mul_le_mul_of_nonneg_right hCoeff hB₀)).trans_eq ?_)
    dsimp [C,B]
    rw [show A+3*H=(A+2*H)+H by omega,pow_add]
    field_simp
    ring
  have hDone := smoothMajorWave_sub_principal_norm_le (a:=a) hq (show 0≤C*S/l^(A+2*H) by positivity) hStep
  rw [Nat.floor_natCast] at hDone
  refine hDone.trans ?_
  calc
    _ ≤ (l^H)^2*(C*S/l^(A+2*H)) := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (by positivity) (by positivity)).mpr hqB) (by positivity)
    _ = _ := by
      rw [← pow_mul,show H*2=2*H by omega,pow_add]
      change l^(2*H) * (C*S/(l^A*l^(2*H))) = C*S/l^A
      field_simp

end
end Patience.Sharp
