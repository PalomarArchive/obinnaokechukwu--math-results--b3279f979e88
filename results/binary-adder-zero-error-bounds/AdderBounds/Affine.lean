module

public import AdderBounds.Parameters

@[expose] public section

/-! # Convert products of tie complements to the affine penalty -/

noncomputable section
open Finset Real
namespace AdderBounds.Bin
open AdderBounds.Rank
variable {t j : ℕ}
theorem affine (ht : 2 ≤ t) {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a ≤ h (leftSize t)) (hb : b ≤ h (rightSize t))
    (hla : a ≤ delta t + u t (leftSize t) * p)
    (hlb : b ≤ delta t + u t (rightSize t) * q) :
    eta t * (a+b-h (rightSize t)-delta t) ≤ cStar t * p * q := by
  have hm := strict_h.monotone (sizes ht).2.1
  have hc := cStar_pos ht
  by_cases hs : a+b ≤ h (rightSize t)+delta t
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (eta_pos ht).le (by linarith))
      (by positivity)
  have ha' : 0 ≤ a - delta t := by linarith
  have hb' : 0 ≤ b - delta t := by linarith
  have hu := u_pos ht le_rfl
  have hv := u_pos ht (sizes ht).2.1
  have hm' := mul_nonneg (sub_nonneg.mpr (ha.trans hm)) (sub_nonneg.mpr hb)
  have h₁ : (h (leftSize t)-delta t) * (a+b-h (rightSize t)-delta t) ≤
      (u t (leftSize t) * p) * (u t (rightSize t)*q) := by
    calc
      _ ≤ (h (rightSize t)-delta t) * (a+b-h (rightSize t)-delta t) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hm _) (by linarith)
      _ ≤ (a-delta t)*(b-delta t) := by linarith only [hm']
      _ ≤ _ := mul_le_mul (by linarith only [hla]) (by linarith only [hlb]) hb' (by positivity)
  rw [eta, div_mul_eq_mul_div,div_le_iff₀ (mul_pos hu hv)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le]

theorem rearrange (ht : 2 ≤ t) {R : ℝ}
    (hs : R - h t + eta t * (R-h (rightSize t)-delta t) ≤ 0) :
    R ≤ upper t := by
  have hδ : 2 * delta t = h t - h (rightSize t) := by unfold delta; ring
  rw [upper,le_sub_comm,div_le_iff₀ (add_pos one_pos (eta_pos ht))]
  linarith only [hs,congrArg (fun z => eta t * z) hδ]

end AdderBounds.Bin
