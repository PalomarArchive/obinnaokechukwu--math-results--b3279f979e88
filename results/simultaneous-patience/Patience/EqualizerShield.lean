module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shielding the selected large entry
The auxiliary and distinguished coordinates of the border system contain
bilinear pairings between approximate coordinate vectors. Bounds here
retain the constants used in §5 of the manuscript. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sum of magnitudes over a finite action set. -/
@[expose] public noncomputable def absMass (u : ι → ℝ) : ℝ := ∑ i, |u i|

private theorem absMass_nonneg (u : ι → ℝ) : 0 ≤ absMass u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem absMass_add_le (u v : ι → ℝ) : absMass (u+v) ≤ absMass u + absMass v := by
  simp only [absMass, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)

private theorem absMass_single [DecidableEq ι] (a : ι) (r : ℝ) : absMass (Pi.single a r) = |r| := by
  simp [absMass, Pi.single_apply, apply_ite abs]

/-- Entrywise boundedness controls the bilinear pairing by a product of
the two absolute masses. -/
public theorem bilinear_abs_le (B : Matrix ι κ ℝ) (M : ℝ) (hB : ∀ i j, |B i j| ≤ M)
    (u : ι → ℝ) (v : κ → ℝ) :
    |u ⬝ᵥ (B *ᵥ v)| ≤ M * absMass u * absMass v := by
  have hrow (i : ι) : |(B *ᵥ v) i| ≤ M * absMass v := by
    calc
      |∑ j, B i j * v j| ≤ ∑ j, |B i j * v j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ j, M * |v j| := by
        simp only [abs_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hB i j) (abs_nonneg (v j))
      _ = _ := (Finset.mul_sum ..).symm
  calc
    |∑ i, u i * (B *ᵥ v) i| ≤ ∑ i, |u i * (B *ᵥ v) i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, |u i| * (M * absMass v) := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold absMass; ring

/-- Exact two-sided error when the row and column are perturbed spikes. -/
public theorem spike_pair_error [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (a : ι) (b : κ)
    (r t : ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    |u ⬝ᵥ (B *ᵥ v) - r * t * B a b| ≤ M *
      (absMass (u - Pi.single a r) * (|t| + absMass (v - Pi.single b t)) +
        |r| * absMass (v - Pi.single b t)) := by
  let u₀ : ι → ℝ := Pi.single a r
  let v₀ : κ → ℝ := Pi.single b t
  have hbase : u₀ ⬝ᵥ (B *ᵥ v₀) = r * t * B a b := by
    change Pi.single a r ⬝ᵥ (B *ᵥ Pi.single b t) = _
    rw [single_dotProduct]; change r * (B a ⬝ᵥ Pi.single b t) = _
    rw [dotProduct_single]; ring
  have herr : u ⬝ᵥ (B *ᵥ v) - r*t*B a b =
      (u-u₀) ⬝ᵥ (B *ᵥ v) + u₀ ⬝ᵥ (B *ᵥ (v-v₀)) := by
    rw [sub_dotProduct, mulVec_sub, dotProduct_sub, hbase]; ring
  have hmv : absMass v ≤ |t| + absMass (v-v₀) := by
    have hh := absMass_add_le (v-v₀) v₀
    rw [sub_add_cancel, absMass_single] at hh
    linarith
  rw [herr]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ M * absMass (u-u₀) * absMass v + M * absMass u₀ * absMass (v-v₀) :=
      add_le_add (bilinear_abs_le B M hB ..) (bilinear_abs_le B M hB ..)
    _ ≤ M * absMass (u-u₀) * (|t|+absMass (v-v₀)) + M * |r| * absMass (v-v₀) := by
      rw [absMass_single]
      gcongr
      exact mul_nonneg hM (absMass_nonneg _)
    _ = _ := by dsimp only [u₀,v₀]; ring


private theorem perturbed_spikes [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (a : ι) (b : κ)
    (r t E F : ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (hu : absMass (u - Pi.single a r) ≤ E) (hv : absMass (v - Pi.single b t) ≤ F) :
    |u ⬝ᵥ (B *ᵥ v) - r * t * B a b| ≤ M * (E * (|t|+F) + |r| * F) := by
  refine (spike_pair_error B M hM hB a b r t u v).trans ?_
  apply mul_le_mul_of_nonneg_left _ hM
  have hv0 := absMass_nonneg (v - Pi.single b t)
  exact add_le_add (mul_le_mul hu (by linarith) (by positivity) ((absMass_nonneg _).trans hu))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

/-- The first-group sign survives the auxiliary correction of size 2|r|.
Here r is the signed leading coefficient at this level, and σ aligns its
sign with that of the selected matrix entry. -/
public theorem auxiliary_sign_shield [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ ℝ)
    (M : ℝ) (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (a : ι) (b : κ)
    (r t σ e : ℝ) (hr : r ≠ 0) (ht : 4 < t) (hσ : |σ|=1)
    (hmain : σ*(r*B a b)=|r| *M) (u : ι → ℝ) (v : κ → ℝ)
    (hu : absMass (u - Pi.single a r) ≤ |r|/64) (hv : absMass (v - Pi.single b t) ≤ t/32)
    (he : |e| ≤ 2*|r|) :
    |r| *M*t/2 < σ*(u ⬝ᵥ (B *ᵥ v)) ∧ 0 < σ*(u ⬝ᵥ (B *ᵥ v) + e) := by
  have ht0 : 0 < t := by linarith
  have hM0 : 0 < M := by linarith
  have hr0 := abs_pos.mpr hr
  have herr := perturbed_spikes B M hM0.le hB a b r t _ _ u v hu hv
  rw [abs_of_pos ht0] at herr
  have hcor : |σ * (u ⬝ᵥ (B *ᵥ v) - r*t*B a b)| ≤
      M*((|r|/64)*(t+t/32)+|r| *(t/32)) := by rwa [abs_mul,hσ,one_mul]
  rw [mul_sub, show σ * (r*t*B a b) = |r| *M*t by linear_combination t*hmain] at hcor
  have hp := mul_pos (mul_pos hr0 hM0) ht0
  have hlow : |r| *M*t/2 < σ*(u ⬝ᵥ (B *ᵥ v)) := by nlinarith [(abs_le.mp hcor).1]
  have hev : |σ*e| ≤ 2*|r| := by rwa [abs_mul,hσ,one_mul]
  have hmt : 4 < M*t := ht.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM ht0.le)
  refine ⟨hlow, ?_⟩
  rw [mul_add]; nlinarith [mul_lt_mul_of_pos_left hmt hr0, (abs_le.mp hev).1]

/-- Bound on the distinguished top coordinate, including the aggregate
remainder. The stated threshold 64 is weaker than the paper's T≥4(128m)³. -/
public theorem top_sign_shield [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ ℝ)
    (M : ℝ) (hM : 1 ≤ M) (hB : ∀ i j, |B i j| ≤ M) (a : ι) (b : κ)
    (γ t δ e : ℝ) (ht : 64 ≤ t) (hg : t/2 ≤ γ) (hg' : γ ≤ t) (hδ : |δ|=1)
    (hmain : δ*B a b=M) (u : ι → ℝ) (v : κ → ℝ)
    (hu : absMass (u - Pi.single a γ) ≤ t/16) (hv : absMass (v - Pi.single b t) ≤ t/32)
    (he : |e| ≤ 8*t+1) : M*t^2/4 < δ*(u ⬝ᵥ (B *ᵥ v) + e) := by
  have ht0 : 0 < t := by linarith
  have hM0 : 0 < M := by linarith
  have hg0 : 0 ≤ γ := by linarith
  have herr := perturbed_spikes B M hM0.le hB a b γ t _ _ u v hu hv
  rw [abs_of_pos ht0, abs_of_nonneg hg0] at herr
  have hcor : |δ * (u ⬝ᵥ (B *ᵥ v) - γ*t*B a b)| ≤
      M*((t/16)*(t+t/32)+γ*(t/32)) := by rwa [abs_mul,hδ,one_mul]
  rw [mul_sub, show δ * (γ*t*B a b) = γ*t*M by linear_combination γ*t*hmain] at hcor
  have hev : |δ*e| ≤ 8*t+1 := by rwa [abs_mul,hδ,one_mul]
  have ht2 : 64*t ≤ M*t^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht ht0.le, mul_le_mul_of_nonneg_right hM (sq_nonneg t)]
  have hγ := mul_le_mul_of_nonneg_right hg (mul_nonneg ht0.le hM0.le)
  have hγ' := mul_le_mul_of_nonneg_right hg' (mul_nonneg ht0.le hM0.le)
  rw [mul_add]
  nlinarith [(abs_le.mp hcor).1,(abs_le.mp hev).1]

end Patience
