module
public import Patience.ButsonMinorMomentDuality
public import Patience.ButsonMinorMomentKernel
public import Patience.ButsonMinorPointFactorSum

/-! The explicit factorized pair kernel in Harper §4, before the
small-range scaling and Erdős–Turán localization estimates. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem orderedRows_kernel_bound (N R : ℕ) (y B T : ℝ) (θ : Fin R → ℝ)
    (c : Fin R → ℂ) (hc : ∀ r, ‖c r‖=1) :
    (∑ w ∈ minorOrderedPairs N y B T,
      ‖∑ r, c r*smoothCircleChar (((w.1*w.2:ℕ):ℝ)*θ r)‖^2) ≤
      ∑ m ∈ (minorOrderedPairs N y B T).image Prod.fst,
        ∑ r : Fin R, ∑ s : Fin R,
          momentIntervalKernel 1 (N/m+1) ((m:ℝ)*(θ r-θ s)) := by
  classical
  let W := minorOrderedPairs N y B T
  let f (m n : ℕ) := ‖∑ r, c r*smoothCircleChar (((m*n:ℕ):ℝ)*θ r)‖^2
  change (∑ w ∈ W, f w.1 w.2) ≤ _
  have hfib : (∑ m ∈ W.image Prod.fst, ∑ w ∈ W with w.1=m, f w.1 w.2) =
      ∑ w ∈ W, f w.1 w.2 :=
    Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem Prod.fst hw) _
  rw [← hfib]
  apply Finset.sum_le_sum
  intro m _
  let U := W.filter (fun w => w.1=m)
  have hu (w : ℕ×ℕ) (hw : w∈U) : w.1=m := (Finset.mem_filter.mp hw).2
  have hinj : Set.InjOn Prod.snd (U : Set (ℕ×ℕ)) := by
    intro a ha b hb h
    exact Prod.ext ((hu a ha).trans (hu b hb).symm) h
  have himage : U.image Prod.snd ⊆ Finset.Ico 1 (N/m+1) := by
    intro n hn
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := Finset.mem_image.mp hn
    have hpm : p=m := hu (p,q) hp
    subst p
    have hw : (m,q)∈minorOrderedPairs N y B T := (Finset.mem_filter.mp hp).1
    have hh := Finset.mem_filter.mp hw
    have hfr := Finset.mem_product.mp hh.1
    refine Finset.mem_Ico.mpr ⟨(mem_friables_iff.mp hfr.2).2.1,Nat.lt_succ_of_le ?_⟩
    exact (Nat.le_div_iff_mul_le (mem_friables_iff.mp hfr.1).2.1).2 (by simpa [mul_comm] using hh.2.2.1)
  have hf (w : ℕ×ℕ) (hw : w∈U) : f w.1 w.2 = f m w.2 := by rw [hu w hw]
  calc
    _ = ∑ w ∈ U, f m w.2 := Finset.sum_congr rfl hf
    _ = ∑ n ∈ U.image Prod.snd, f m n := (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.Ico 1 (N/m+1), f m n :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      simpa only [f,Nat.cast_mul] using weightedPhaseSquare_interval_le_kernel 1 (N/m+1) m θ c hc

/-- The exact geometric-pair bound of the first Harper split, keeping
the discarded small friable range as its actual count. In the manuscript
one then puts B=γ³N and T=N/(yK), and uses the separate scaling estimate
to absorb the last term. No absorption hypothesis is assumed here. -/
theorem smoothCircleWave_large_values_factor_rows {N R : ℕ} (hN : 0<N) (y γ B T : ℝ)
    (hγ : 0<γ) (hT : 1≤T) (hBT : T<B) (θ : Fin R → ℝ)
    (hθ : ∀ r, γ * (friables N y).card ≤ ‖smoothCircleWave N y (θ r)‖) :
    γ^2*(R:ℝ)^2*(friables N y).card ≤
      (∑ m ∈ (minorOrderedPairs N y B T).image Prod.fst,
        ∑ r : Fin R, ∑ s : Fin R, momentIntervalKernel 1 (N/m+1) ((m:ℝ)*(θ r-θ s))) +
      (R:ℝ)^2 * ((friables N y).filter (fun z : ℕ => (z:ℝ)<B)).card := by
  classical
  obtain ⟨c,hc,hs⟩ := smoothCircleWave_large_values_cs hN y γ hγ θ hθ
  let f (n : ℕ) := ‖∑ r, c r*smoothCircleChar ((n:ℝ)*θ r)‖^2
  let S := friables N y
  let M := S.filter (fun z : ℕ => (z:ℝ)<B)
  have he : (∑ z ∈ S, f z) =
      (∑ w ∈ minorOrderedPairs N y B T, f (w.1*w.2)) + ∑ z ∈ M, f z := by
    rw [minorOrderedPairs_sum N y B T hT hBT]
    simpa only [S,M,not_le] using
      (Finset.sum_filter_add_sum_filter_not (friables N y) (fun z : ℕ => B≤(z:ℝ)) f).symm
  have hf (z : ℕ) : f z≤(R:ℝ)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hw (u : ℝ) : ‖smoothCircleChar u‖=1 := by
      simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
    exact (norm_sum_le _ _).trans_eq (by simp [hw,hc])
  have hsmall : (∑ z ∈ M, f z) ≤ (R:ℝ)^2*M.card := by
    exact (Finset.sum_le_sum (fun z _ => hf z)).trans_eq (by simp [nsmul_eq_mul,mul_comm])
  refine hs.trans ?_
  change (∑ z ∈ S, f z) ≤ _
  rw [he]
  exact add_le_add (orderedRows_kernel_bound N R y B T θ c hc) hsmall

end
end Patience.Sharp
