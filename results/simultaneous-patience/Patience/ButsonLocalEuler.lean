module
public import Patience.ButsonLocalDensity
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The Euler-product convergence step of the proof of Proposition 8.4

The arithmetic estimates identifying and bounding the local limits remain
explicit premises. The conclusion uses actual local-density limits and
does not add an axiom or state the representation asymptotic. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology
noncomputable section

abbrev LocalPrime := {p : ℕ // p.Prime}

/-- From the source's primewise decay with exponent 1−3α+ε<−1 and
positive factors, the Euler product converges to a positive value. -/
theorem positive_localEuler_of_decay (β : LocalPrime → ℝ) (C σ : ℝ)
    (_hC : 0≤C) (hσ : σ < -1) (hpos : ∀ p, 0<β p)
    (hdecay : ∀ p : LocalPrime, |β p-1| ≤ C*(p.val:ℝ)^σ) :
    Multipliable β ∧ 0 < ∏' p, β p := by
  have hn := (summable_nat_rpow.mpr hσ).mul_left C
  have hp : Summable (fun p : LocalPrime => C*(p.val:ℝ)^σ) :=
    hn.comp_injective Subtype.val_injective
  have hsum : Summable (fun p => β p-1) := hp.of_norm_bounded
    (fun p => by simpa only [norm_eq_abs] using hdecay p)
  have hlog := summable_log_one_add_of_summable hsum
  have hl : Summable (fun p => log (β p)) := by simpa only [add_sub_cancel] using hlog
  refine ⟨multipliable_of_summable_log hpos hl,?_⟩
  rw [← rexp_tsum_eq_tprod hpos hl]
  exact exp_pos _

/-- Degree-one, three-summand assembly of the source product argument.
The local limits and uniform decay estimate are inputs. The displayed
cutoff inequality makes the decay bound strictly smaller than one for
all p>y, as used in the source. Positivity for p≤y follows from the weights. -/
theorem localEuler_pos_of_published_estimates (N : ℕ) {α y ε C : ℝ}
    (hα : 2/3<α) (ha : α≤1) (_hε₀ : 0<ε) (hε : ε<3*α-2) (hC : 0≤C)
    (β : LocalPrime → ℝ)
    (hlim : ∀ p : LocalPrime,
      Tendsto (fun m : ℕ => localSmoothDensity p.val m N p.property α y) atTop (𝓝 (β p)))
    (hdecay : ∀ p : LocalPrime, |β p-1| ≤ C*(p.val:ℝ)^(1-3*α+ε))
    (hy : 0<y) (hcutoff : C*y^(1-3*α+ε)<1) :
    Multipliable β ∧ 0 < ∏' p, β p := by
  apply positive_localEuler_of_decay β C (1-3*α+ε) hC (by linarith) _ hdecay
  intro p
  by_cases hp : (p.val:ℝ)≤y
  · exact localSmoothLimit_pos_of_small_prime p.property (by linarith only [hα]) ha hp (hlim p)
  · have hp' : y ≤ (p.val:ℝ) := (lt_of_not_ge hp).le
    have hpow := rpow_le_rpow_of_nonpos hy hp' (show 1-3*α+ε≤0 by linarith only [hε])
    have hh := ((hdecay p).trans (mul_le_mul_of_nonneg_left hpow hC)).trans_lt hcutoff
    have he := (abs_lt.mp hh).1
    linarith

end
end Patience.Sharp
