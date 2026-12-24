module
public import Patience.ButsonMinorPointRankinAbsorb

/-! # dBT §5.2 forward adjoining endpoints

The final covering shell can have a right endpoint slightly above
the local anchor Y. For Y≤t≤G Y for fixed G≥1, the actual logarithmic numerator is
bounded by its value tested at α(Y), and true variance comparison
bounds the prefactor. This is the one-sided constant form of the
source forward local estimate Lemma 5.1, with explicit actual HT
model comparison left to the consumer. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Actual forward count comparison up to a fixed multiplicative overshoot on the
comparable-log window. It only needs true Ψ model bounds at the
two displayed comparable-log endpoints. -/
theorem minorTrueSmoothCount_forward_of_model {κ : ℕ} (hκ : 2≤κ)
    {ε G : ℝ} (hε : 0<ε) (hG : 1≤G) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ Y t A B : ℝ, (N:ℝ)^ε≤Y → Y≤t → t≤G*Y → t≤N → 0≤A → 0≤B →
        friableCountReal t y≤A*friableSaddleMainModel t y →
        friableSaddleMainModel Y y≤B*friableCountReal Y y →
        friableCountReal t y≤(C*A*B)*friableCountReal Y y*(t/Y)^(smoothSaddle N y) := by
  obtain ⟨D,hD,hvar⟩ := friableSaddleVariance_polylog_range hκ hε
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hk2 : (2:ℝ)≤κ := by exact_mod_cast hκ
  let a : ℝ := 1-3/(2*(κ:ℝ))
  have ha : 0<a := by
    dsimp [a]
    have hh := (div_lt_one (by positivity : (0:ℝ)<2*(κ:ℝ))).2 (show (3:ℝ)<2*κ by linarith)
    linarith
  have haL : a<1-1/(κ:ℝ) := by
    dsimp [a]
    have hh := (div_lt_div_iff₀ hk0 (by positivity : (0:ℝ)<2*κ)).2
      (show (1:ℝ)*(2*κ)<3*κ by linarith)
    linarith
  let R := √(4*D)
  let C := G*R/a
  have hR : 0<R := sqrt_pos.mpr (by positivity)
  have hG0 := zero_lt_one.trans_le hG
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hvar,minorLocalSaddle_range_polylog hk hε ha haL,
    saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)] with N hv hRange hy hN
  dsimp only
  intro Y t A B hNY hYt ht2 htN hA hB hmt hmY
  let y := saddleCutoff κ N
  let α := smoothSaddle Y y
  let β := smoothSaddle t y
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hY1 := (one_lt_rpow hN1 hε).trans_le hNY
  have hY0 := zero_lt_one.trans hY1
  have ht1 := hY1.trans_le hYt
  have ht0 := zero_lt_one.trans ht1
  have hY := hYt.trans htN
  have hNt := hNY.trans hYt
  have ⟨haα,hα1⟩ := hRange Y hNY hY
  have ⟨haβ,_⟩ := hRange t hNt htN
  have hα := ha.trans_le haα
  have hβ := ha.trans_le haβ
  have hYn : 1≤t/Y := (le_div_iff₀ hY0).2 (by simpa using hYt)
  have hY2 : t/Y≤G := (div_le_iff₀ hY0).2 ht2
  have hLog := log_le_log hY0 hYt
  have hLogy : 0≤log y := log_nonneg (by linarith [hy.1])
  let V₁ := √(2*π*friableSaddleVariance y α)
  let V₂ := √(2*π*friableSaddleVariance y β)
  have hV₁ : 0<V₁ := sqrt_pos.mpr (mul_pos (by positivity) (friableSaddleVariance_pos hy.1 hα))
  have hV₂ : 0<V₂ := sqrt_pos.mpr (mul_pos (by positivity) (friableSaddleVariance_pos hy.1 hβ))
  have hV : V₁≤R*V₂ := by
    have he : R*V₂=√((4*D)*(2*π*friableSaddleVariance y β)) := by
      dsimp [R,V₂]
      rw [sqrt_mul (x:=4*D) (by positivity)]
    rw [he]
    apply sqrt_le_sqrt
    have h₁ := (hv Y hNY hY).2
    have h₂ := (hv t hNt htN).1
    have h₃ := mul_le_mul_of_nonneg_right hLog hLogy
    dsimp [α,β,y] at *
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤2*π),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(4*D)*(2*π)),
      mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤(2*π)*D)]
  have hZ : t^β*friableRealZeta y β≤t^α*friableRealZeta y α :=
    friableSaddleNumerator_min ht1 hy.1 hα
  have hscale : (t/Y)^α≤G := (rpow_le_rpow_of_exponent_le hYn hα1).trans
    ((rpow_one _).trans_le hY2)
  have hmodel : friableSaddleMainModel t y≤C*friableSaddleMainModel Y y := by
    change (t^β*friableRealZeta y β)/(β*V₂)≤C*((Y^α*friableRealZeta y α)/(α*V₁))
    have hp₁ := mul_pos hα hV₁
    have hp₂ := mul_pos hβ hV₂
    have hden : α*V₁≤(R/a)*(β*V₂) := by
      calc
        _ ≤ 1*(R*V₂) := mul_le_mul hα1 hV hV₁.le (by norm_num)
        _ ≤ (R/a)*(β*V₂) := by
          have hh : 1≤β/a := (le_div_iff₀ ha).2 (by simpa using haβ)
          have hl := mul_le_mul_of_nonneg_left hh (show 0≤R*V₂ by positivity)
          calc
            _ = (R*V₂)*1 := by ring
            _ ≤ (R*V₂)*(β/a) := hl
            _ = _ := by ring
    have hnum : t^β*friableRealZeta y β≤G*(Y^α*friableRealZeta y α) := by
      refine hZ.trans ?_
      have he : t^α*friableRealZeta y α=(t/Y)^α*(Y^α*friableRealZeta y α) := by
        rw [div_rpow ht0.le hY0.le]
        have hYp : Y^α≠0 := (rpow_pos_of_pos hY0 _).ne'
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right hscale (mul_nonneg (by positivity) (friableRealZeta_pos y hα).le)
    apply (div_le_iff₀ hp₂).2
    have he : C*((Y^α*friableRealZeta y α)/(α*V₁))*(β*V₂)=
        (C*(Y^α*friableRealZeta y α)*(β*V₂))/(α*V₁) := by ring
    rw [he]
    apply (le_div_iff₀ hp₁).2
    have h := mul_le_mul hnum hden hp₁.le (mul_nonneg hG0.le
      (mul_nonneg (by positivity) (friableRealZeta_pos y hα).le))
    exact h.trans_eq (by dsimp [C]; ring)
  have hαN := (smoothSaddle_spec hN1 hy.1).1
  have hp : 1≤(t/Y)^(smoothSaddle N y) := one_le_rpow hYn hαN.le
  have hh := hmt.trans (mul_le_mul_of_nonneg_left hmodel hA)
  have hg' : friableCountReal t y≤(C*A*B)*friableCountReal Y y := by
    calc
      _ ≤ A*(C*friableSaddleMainModel Y y) := hh
      _ = (A*C)*friableSaddleMainModel Y y := by ring
      _ ≤ (A*C)*(B*friableCountReal Y y) := mul_le_mul_of_nonneg_left hmY (by positivity)
      _ = _ := by ring
  exact hg'.trans (le_mul_of_one_le_right (by unfold friableCountReal; positivity) hp)

end
end Patience.Sharp
