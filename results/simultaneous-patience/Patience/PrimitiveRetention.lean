module
public import Patience.PrimitiveObserved
public import Patience.PrimitiveSparseTails

/-! # Probability of losing the first projected block's volume -/

namespace Patience.Primitive

open Matrix

private theorem prob_mono {a : Type} [Fintype a] (μ : FiniteLaw a) {E F : a → Prop}
    (h : ∀ x, E x → F x) : μ.prob E ≤ μ.prob F := by
  classical
  unfold FiniteLaw.prob
  apply Finset.sum_le_sum; intro x _
  by_cases he : E x
  · simp [he,h x he]
  · by_cases hf : F x <;> simp [he,hf,μ.nonneg]

/-- A finite, unconditional probability bound for the sparse first block, not a
postulated good-volume event. A zero determinant is counted separately because Lean
defines log 0 = 0. -/
public theorem firstBlock_loss_probability {h s t f q : ℕ} (hh : 0 < h) (hq : 0 < q)
    (S : Fin h → Fin s → Bool) (horth : (signs S)ᵀ * signs S = (h : ℝ) • 1)
    (hz : (signs S)ᵀ * ones h s = 0) (r : ℕ) (small : 16*(r:ℝ)^2 ≤ (q:ℝ)^2*h)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (experiment (s := s) (t := t) (f := f) hh u hu hu').prob (fun x =>
      let P := (-(Real.sqrt h)⁻¹) • ((signs S)ᵀ*firstBlock q S x)
      P.det = 0 ∨ Real.log |P.det| < s*Real.log (q*Real.sqrt h/2)-20*r) ≤
      h*((s.choose (r+1) : ℝ)*u^(r+1)) + s*((h.choose (r+1) : ℝ)*u^(r+1)) := by
  refine (prob_mono _ ?_).trans (change_count_tail hh (r+1) u hu hu')
  intro x hx
  by_contra! hgood
  obtain ⟨hrow,hcol⟩ := hgood
  have hr := firstBlock_projected_log hh hq S x horth hz r small
    (fun i => Nat.le_of_lt_succ (hrow i)) (fun j => Nat.le_of_lt_succ (hcol j))
  exact hx.elim hr.1 (not_lt.mpr hr.2)

private theorem binomial_tail_exp (n a : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (n.choose a : ℝ)*u^a ≤ Real.exp (2*u*n - a*Real.log 2) := by
  by_cases ha : a ≤ n
  · have hterm : (2*u)^a * (n.choose a : ℝ) ≤ (2*u+1)^n := by
      rw [add_pow]; simp only [one_pow, mul_one]
      apply Finset.single_le_sum (fun k _ => ?_) (Finset.mem_range.mpr (by omega : a < n+1))
      positivity
    rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
      le_div_iff₀ (by positivity), Real.exp_mul_natCast]
    calc
      _ = (2*u)^a * n.choose a := by ring
      _ ≤ _ := hterm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha), (Real.exp_pos _).le]

/-- At sparse rate u, a logarithmic per-row/column budget gives a vanishing explicit
failure bound 2/h³ for the first real block of the same three-stage experiment. -/
public theorem firstBlock_loss_polynomial {h s t f q : ℕ} (hh : 0 < h) (hs : s ≤ h) (hq : 0 < q)
    (S : Fin h → Fin s → Bool) (horth : (signs S)ᵀ * signs S = (h : ℝ) • 1)
    (hz : (signs S)ᵀ * ones h s = 0) (r : ℕ) (small : 16*(r:ℝ)^2 ≤ (q:ℝ)^2*h)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (budget : 2*u*h + 4*Real.log h ≤ ((r+1 : ℕ) : ℝ)*Real.log 2) :
    (experiment (s := s) (t := t) (f := f) hh u hu hu').prob (fun x =>
      let P := (-(Real.sqrt h)⁻¹) • ((signs S)ᵀ*firstBlock q S x)
      P.det = 0 ∨ Real.log |P.det| < s*Real.log (q*Real.sqrt h/2)-20*r) ≤ 2/(h:ℝ)^3 := by
  refine (firstBlock_loss_probability hh hq S horth hz r small u hu hu').trans ?_
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have bound (n : ℕ) (hn : n ≤ h) : (n.choose (r+1) : ℝ)*u^(r+1) ≤ (h:ℝ)⁻¹^4 := by
    refine (binomial_tail_exp n (r+1) u hu).trans ?_
    have hn' : (n:ℝ) ≤ h := by exact_mod_cast hn
    calc
      _ ≤ Real.exp (-(4*Real.log h)) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hn' hu])
      _ = _ := by rw [Real.exp_neg,show (4:ℝ)*Real.log h = (4:ℕ)*Real.log h by norm_num,
        Real.exp_natCast_mul, Real.exp_log hh', inv_pow]
  calc
    _ ≤ (h:ℝ)*(h:ℝ)⁻¹^4 + (s:ℝ)*(h:ℝ)⁻¹^4 := add_le_add
      (mul_le_mul_of_nonneg_left (bound s hs) (by positivity))
      (mul_le_mul_of_nonneg_left (bound h le_rfl) (by positivity))
    _ ≤ (h:ℝ)*(h:ℝ)⁻¹^4 + (h:ℝ)*(h:ℝ)⁻¹^4 := by gcongr
    _ = _ := by field_simp; ring

end Patience.Primitive
