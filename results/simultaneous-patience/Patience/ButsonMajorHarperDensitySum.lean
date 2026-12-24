module
public import Patience.ButsonMajorHarperDensityBins
public import Patience.ButsonMajorHarperQuantPositiveFormula

/-! # Harper A.1: convert an actual log-free zero count into the residue bound

The geometric bins retain actual analytic multiplicities. The only
arithmetic premise in this step is the cumulative log-free count. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset
noncomputable section

private theorem harper_grouped_density {ι : Type*} (S : Finset ι) (β μ : ι→ℝ)
    {x Q ε a D : ℝ} (hx : 1<x) (hQ : 1≤Q) (hxQ : Q≤x^((1/60):ℝ))
    (hε : 0<ε) (ha : 0<a) (hεx : a≤ε*Real.log x) (hD : 0≤D)
    (hβ : ∀ w∈S, 1/2≤β w ∧ β w≤1-ε) (hμ : ∀ w∈S, 0≤μ w)
    (hDensity : ∀ σ∈Set.Icc (1/2:ℝ) 1,
      ∑ w ∈ S.filter (fun w => σ≤β w), μ w≤D*Q^(3*(1-σ))) :
    ∑ w ∈ S, μ w*x^(β w)≤
      D*x^(1-(9/10:ℝ)*ε)/(1-Real.exp (-(9/10:ℝ)*a)) := by
  classical
  let k (w : ι) : ℕ := ⌊(1-β w)/ε⌋₊
  have hx₀ := zero_lt_one.trans hx
  have hk₁ (w : ι) (hw : w∈S) : 1≤k w := by
    apply Nat.le_floor
    apply (le_div_iff₀ hε).mpr
    norm_num
    linarith [(hβ w hw).2]
  have hk₂ (w : ι) (hw : w∈S) : β w≤1-ε*(k w:ℝ) := by
    have hb := (hβ w hw).2
    have h := (le_div_iff₀ hε).mp
      (Nat.floor_le (show 0≤(1-β w)/ε from div_nonneg (by linarith) hε.le))
    change (k w:ℝ)*ε≤1-β w at h
    linarith only [h, mul_comm (k w:ℝ) ε]
  have hk₃ (w : ι) : 1-ε*((k w:ℝ)+1)≤β w := by
    have h := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one ((1-β w)/ε))
    change 1-β w<((k w:ℝ)+1)*ε at h
    linarith only [h, mul_comm ((k w:ℝ)+1) ε]
  have hgroup (j : ℕ) (hj : j∈S.image k) :
      ∑ w ∈ S.filter (fun w => k w=j), μ w*x^(β w)≤
        (D*x)* (x^(-ε*(j:ℝ))*Q^(3*ε*((j:ℝ)+1))) := by
    let σ := max (1/2:ℝ) (1-ε*((j:ℝ)+1))
    have hσ : σ∈Set.Icc (1/2:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num)
      (by exact sub_le_self _ (show 0≤ε*((j:ℝ)+1) by positivity))⟩
    have hsub : S.filter (fun w => k w=j) ⊆ S.filter (fun w => σ≤β w) := by
      intro w hw
      obtain ⟨hwS,he⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hwS,max_le (hβ w hwS).1 ?_⟩
      rw [← he]
      exact hk₃ w
    have hmass := (sum_le_sum_of_subset_of_nonneg hsub
      (fun w hw _ => hμ w (mem_filter.mp hw).1)).trans (hDensity σ hσ)
    have hσj : 3*(1-σ)≤3*ε*((j:ℝ)+1) := by
      have hJ : 1-ε*((j:ℝ)+1)≤σ := le_max_right _ _
      linarith
    have hmass' := hmass.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ hσj) hD)
    calc
      _ ≤ ∑ w ∈ S.filter (fun w => k w=j), μ w*x^(1-ε*(j:ℝ)) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨hwS,he⟩ := mem_filter.mp hw
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le
          (by rw [← he]; exact hk₂ w hwS)) (hμ w hwS)
      _ ≤ (D*Q^(3*ε*((j:ℝ)+1)))*x^(1-ε*(j:ℝ)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hmass' (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg,Real.rpow_add hx₀,Real.rpow_one]
        ring
  calc
    _ = ∑ j∈S.image k, ∑ w∈S.filter (fun w => k w=j), μ w*x^(β w) := by
      symm
      exact sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem k hw) (fun w => μ w*x^(β w))
    _ ≤ ∑ j∈S.image k, (D*x)*(x^(-ε*(j:ℝ))*Q^(3*ε*((j:ℝ)+1))) :=
      sum_le_sum hgroup
    _ ≤ (D*x)*(x^(-(9/10:ℝ)*ε)/(1-Real.exp (-(9/10:ℝ)*a))) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left (smoothHarperDensityBins_geometric hx hQ hxQ hε ha hεx _ ?_)
        (mul_nonneg hD hx₀.le)
      rintro j hj
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      exact hk₁ w hw
    _ = _ := by
      rw [show 1-(9/10:ℝ)*ε=1+(-(9/10:ℝ)*ε) by ring, Real.rpow_add hx₀, Real.rpow_one]
      ring

/-- Actual ordinary shifted-pole residues on a positive contour, with
the exact cumulative multiplicity count as the input. -/
theorem smoothHarperPositive_zero_sum_of_density {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {τ x Q ε a D E : ℝ}
    (hx : 1<x) (hQ : 1≤Q) (hE : 0<E) (hxQ : Q^(E/3)≤x^((1/60):ℝ))
    (hε : 0<ε) (ha : 0<a) (hεx : a≤ε*Real.log x) (hD : 0≤D)
    (S : Finset ℂ) (hS : ∀ w∈S, 5/6≤w.re ∧ w.re≤1-ε)
    (hDensity : ∀ σ∈Set.Icc (1/2:ℝ) 1,
      ∑ w ∈ S.filter (fun w => σ≤w.re),
        (analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℝ)≤D*Q^(E*(1-σ))) :
    ‖∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℕ):ℂ)*
      Complex.exp (w*(Real.log x:ℂ))/w)‖≤
    (6/5)*D*x^(1-(9/10:ℝ)*ε)/(1-Real.exp (-(9/10:ℝ)*a)) := by
  let μ (w : ℂ) : ℝ := analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I)
  have hμ (w : ℂ) : 0≤μ w := by unfold μ; positivity
  have hx₀ := zero_lt_one.trans hx
  have hQ' : 1≤Q^(E/3) := one_le_rpow hQ (by positivity)
  have hDensity' (σ : ℝ) (hσ : σ∈Set.Icc (1/2:ℝ) 1) :
      ∑ w ∈ S.filter (fun w => σ≤w.re), μ w≤D*(Q^(E/3))^(3*(1-σ)) := by
    rw [← Real.rpow_mul (zero_le_one.trans hQ),show (E/3)*(3*(1-σ))=E*(1-σ) by ring]
    exact hDensity σ hσ
  have hG := harper_grouped_density S Complex.re μ hx hQ' hxQ hε ha hεx hD
    (fun w hw => ⟨(by norm_num : (1/2:ℝ)≤5/6).trans (hS w hw).1,(hS w hw).2⟩)
    (fun w _ => hμ w) hDensity'
  calc
    _ ≤ ∑ w∈S, ‖(-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℕ):ℂ)*
      Complex.exp (w*(Real.log x:ℂ))/w)‖ := norm_sum_le _ _
    _ ≤ ∑ w∈S, (6/5:ℝ)*(μ w*x^(w.re)) := by
      apply sum_le_sum
      intro w hw
      have hnorm : (5/6:ℝ)≤‖w‖ := (hS w hw).1.trans (Complex.re_le_norm w)
      rw [norm_div,norm_mul,norm_neg,Complex.norm_natCast,Complex.norm_exp,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm w.re,
        ← Real.rpow_def_of_pos hx₀]
      change μ w*x^(w.re)/‖w‖≤_
      calc
        _ ≤ μ w*x^(w.re)/(5/6) := div_le_div_of_nonneg_left
          (mul_nonneg (hμ w) (by positivity)) (by norm_num) hnorm
        _ = _ := by ring
    _ ≤ (6/5:ℝ)*(D*x^(1-(9/10:ℝ)*ε)/(1-Real.exp (-(9/10:ℝ)*a))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = _ := by ring

end
end Patience.Sharp
