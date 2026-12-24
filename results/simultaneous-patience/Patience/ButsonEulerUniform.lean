module
public import Patience.ButsonEulerUniformBounds

/-! # Uniform convergence and positive bounds for the actual Euler product

This is the prime-product part of Drappeau–Shao Proposition 8.4 in
degree one with three summands. The series indexed by composite
moduli and the circle-method estimates are not invoked. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- The actual source Euler product of the prime-power limits. -/
def localConductorEuler (N : ℕ) (α y : ℝ) : ℝ :=
  ∏' p : LocalPrime, localConductorLimit p.val N p.property α y

private theorem positive_product_of_uniformDeviation {a : ℝ} (ha : 2/3<a)
    (f : LocalPrime → ℝ) (hf : ∀ p, 0<f p) {D : ℝ}
    (hg : ∀ p : LocalPrime, |f p-1| ≤ D * localUniformDeviation a p.val) :
    Multipliable f ∧ 0 < ∏' p, f p := by
  have hn := (localUniformDeviation_summable ha).mul_left D
  have hsum : Summable (fun p => f p-1) := hn.of_norm_bounded
    (fun p => by simpa only [norm_eq_abs] using hg p)
  have hl : Summable (fun p => log (f p)) := by
    simpa only [add_sub_cancel] using summable_log_one_add_of_summable hsum
  refine ⟨multipliable_of_summable_log hf hl,?_⟩
  rw [← rexp_tsum_eq_tprod hf hl]
  exact exp_pos _

private theorem tprod_le_of_nonneg {f g : LocalPrime → ℝ}
    (hf : Multipliable f) (hg : Multipliable g)
    (h₀ : ∀ p, 0≤f p) (hle : ∀ p, f p≤g p) :
    (∏' p, f p) ≤ ∏' p, g p := by
  apply le_of_tendsto_of_tendsto' hf.hasProd hg.hasProd
  intro s
  exact Finset.prod_le_prod₀ (fun p _ => h₀ p) (fun p _ => hle p)

/-- Choose a cutoff depending only on the fixed lower endpoint (a).
For every larger friability cutoff, all actual local factors are
positive and the actual Euler product converges between positive
uniform bounds. No local limits or arithmetic estimates are inputs. -/
theorem localConductorEuler_uniform_bounds {a : ℝ} (ha : 2/3<a) (ha1 : a≤1) :
    ∃ Y c C : ℝ, 2≤Y ∧ 0<c ∧ 0<C ∧
      ∀ (N : ℕ) (α y : ℝ), a≤α → α≤1 → Y≤y →
        (∀ p : LocalPrime, 0 < localConductorLimit p.val N p.property α y) ∧
        Multipliable (fun p : LocalPrime => localConductorLimit p.val N p.property α y) ∧
        c≤localConductorEuler N α y ∧ localConductorEuler N α y≤C := by
  have he : ∀ᶠ x : ℝ in atTop, localUniformDeviation a x < 1/2 :=
    (localUniformDeviation_tendsto_zero ha).eventually_lt_const (by norm_num)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 he
  let Y := max 2 Y₀
  have hY : 2≤Y := le_max_left _ _
  have hYsmall : ∀ x : ℝ, Y≤x → localUniformDeviation a x < 1/2 :=
    fun x hx => hY₀ x ((le_max_right _ _).trans hx)
  let δ (p : LocalPrime) := localUniformDeviation a p.val
  let L (p : LocalPrime) :=
    if δ p < 1/2 then 1-δ p else (localUniformRatio p.val a)^3
  let U (p : LocalPrime) := 1+δ p
  have hd (p : LocalPrime) : 0≤δ p := localUniformDeviation_nonneg ha (by positivity)
  have hL (p : LocalPrime) : 0<L p := by
    unfold L
    split_ifs with h
    · linarith
    · exact pow_pos (localUniformRatio_pos p.property (by linarith)) _
  have hU (p : LocalPrime) : 0<U p := by dsimp [U]; linarith only [hd p]
  have hLd (p : LocalPrime) : |L p-1| ≤ 2*δ p := by
    unfold L
    split_ifs with h
    · rw [abs_le]
      constructor <;> linarith only [hd p]
    · have h0 := (pow_pos (localUniformRatio_pos p.property (by linarith : 0<a)) 3).le
      have h1 : (localUniformRatio p.val a)^3≤1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (localUniformRatio_pos p.property (by linarith)).le
          (localUniformRatio_le_one p.property ha1) 3
      rw [abs_le]
      constructor <;> linarith only [not_lt.mp h, h0, h1]
  have hUd (p : LocalPrime) : |U p-1| ≤ 1*δ p := by
    simp [U,abs_of_nonneg (hd p)]
  obtain ⟨hLm,hLp⟩ := positive_product_of_uniformDeviation ha L hL hLd
  obtain ⟨hUm,hUp⟩ := positive_product_of_uniformDeviation ha U hU hUd
  refine ⟨Y,∏' p,L p,∏' p,U p,hY,hLp,hUp,?_⟩
  intro N α y haα hα hYy
  let β (p : LocalPrime) := localConductorLimit p.val N p.property α y
  have hb (p : LocalPrime) : |β p-1| ≤ δ p :=
    localConductorLimit_uniform_deviation p.property N ha haα hα y
  have hlb (p : LocalPrime) : L p≤β p := by
    unfold L
    split_ifs with h
    · linarith only [(abs_le.mp (hb p)).1]
    · have hpy : (p.val:ℝ)≤y := by
        by_contra! hn
        exact h (hYsmall _ (hYy.trans hn.le))
      exact localConductorLimit_ge_ratio_cube p.property N ha haα hα hpy
  have hub (p : LocalPrime) : β p≤U p := by
    dsimp [U]
    linarith only [(abs_le.mp (hb p)).2]
  have hβp (p : LocalPrime) := (hL p).trans_le (hlb p)
  obtain ⟨hβm,_⟩ := positive_product_of_uniformDeviation ha β hβp (D := 1)
    (fun p => by simpa only [one_mul] using hb p)
  exact ⟨hβp,hβm,tprod_le_of_nonneg hLm hβm (fun p => (hL p).le) hlb,
    tprod_le_of_nonneg hβm hUm (fun p => (hβp p).le) hub⟩

end
end Patience.Sharp
