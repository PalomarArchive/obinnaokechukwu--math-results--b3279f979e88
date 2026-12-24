module
public import Patience.ButsonLocalWeights
public import Mathlib.Topology.Order.OrderClosed

/-! # The exact finite local density in the published (8.2), k=1, s=3 -/

@[expose] public section
namespace Patience.Sharp
open Finset Filter Real
open scoped Topology
noncomputable section

/-- The scaled congruence probability before taking the limit in (8.2).
The sum ranges over all three residues; linear congruence is equality in ZMod. -/
def localSmoothDensity (p m N : ℕ) (hp : p.Prime) (α y : ℝ) : ℝ :=
  letI : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  (p:ℝ)^m * ∑ a : ZMod (p^m), ∑ b : ZMod (p^m), ∑ c : ZMod (p^m),
    if a+b+c=(N : ZMod (p^m)) then
      localSmoothWeight p m α y a * localSmoothWeight p m α y b * localSmoothWeight p m α y c
    else 0

/-- In the degree-one specialization the third residue is determined by
the first two. This identity retains the weights of all three residues. -/
theorem localSmoothDensity_pairs (p m N : ℕ) (hp : p.Prime) (α y : ℝ)
    [NeZero (p^m)] :
    localSmoothDensity p m N hp α y =
      (p:ℝ)^m * ∑ a : ZMod (p^m), ∑ b : ZMod (p^m),
        localSmoothWeight p m α y a * localSmoothWeight p m α y b *
          localSmoothWeight p m α y ((N : ZMod (p^m)) - (a+b)) := by
  classical
  unfold localSmoothDensity
  congr 1
  apply sum_congr rfl fun a _ => ?_
  apply sum_congr rfl fun b _ => ?_
  let c₀ := (N : ZMod (p^m)) - (a+b)
  have he (c : ZMod (p^m)) : a+b+c=(N : ZMod (p^m)) ↔ c=c₀ := by
    constructor
    · intro h; dsimp [c₀]; rw [← h]; abel
    · intro h; rw [h]; dsimp [c₀]; abel
  simp only [he,sum_ite_eq',mem_univ,ite_true,c₀]

/-- Finite version of the source comparison with the uniform density.
The uniform scaled density is one for a linear congruence. -/
theorem localSmoothDensity_ge_ratio_cube {p m : ℕ} (N : ℕ) (hp : p.Prime) (hm : 0<m)
    {α y : ℝ} (hα : 0<α) (ha : α≤1) (hpy : (p:ℝ)≤y) :
    (localUniformRatio p α)^3 ≤ localSmoothDensity p m N hp α y := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let t := (p:ℝ)^m
  let r := localUniformRatio p α
  have ht : 0<t := pow_pos (by exact_mod_cast hp.pos) _
  have hr : 0<r := localUniformRatio_pos hp hα
  have hw (b : ZMod (p^m)) : t⁻¹*r ≤ localSmoothWeight p m α y b :=
    localSmoothWeight_ge_uniform hp hm hα ha hpy b
  have ht' : 0≤t⁻¹*r := (mul_pos (inv_pos.mpr ht) hr).le
  have htt : t*(t*(t*((t⁻¹*r)*(t⁻¹*r)*(t⁻¹*r))))=r^3 := by field_simp
  rw [localSmoothDensity_pairs]
  calc
    r^3 = t * ∑ _a : ZMod (p^m), ∑ _b : ZMod (p^m), (t⁻¹*r)*(t⁻¹*r)*(t⁻¹*r) := by
      simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
      exact htt.symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      exact mul_le_mul (mul_le_mul (hw a) (hw b) ht' (ht'.trans (hw a)))
        (hw ((N : ZMod (p^m)) - (a+b))) ht' (mul_nonneg (ht'.trans (hw a)) (ht'.trans (hw b)))

/-- If the limit in (8.2) is supplied, the published pointwise comparison
proves strict positivity for the small primes, rather than assuming it. -/
theorem localSmoothLimit_pos_of_small_prime {p N : ℕ} (hp : p.Prime)
    {α y β : ℝ} (hα : 0<α) (ha : α≤1) (hpy : (p:ℝ)≤y)
    (hlim : Tendsto (fun m : ℕ => localSmoothDensity p m N hp α y) atTop (𝓝 β)) :
    0<β := by
  exact (pow_pos (localUniformRatio_pos hp hα) 3).trans_le
    (ge_of_tendsto hlim ((eventually_gt_atTop (0:ℕ)).mono
      fun m hm => localSmoothDensity_ge_ratio_cube N hp hm hα ha hpy))

end
end Patience.Sharp
