module
public import Patience.UpperVertex
public import Patience.Rank
import Mathlib.Tactic.Linarith
/-! # Restriction of extreme strategies to their actual positive support -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Upper

/-- Extend coefficients on a chosen set of actions by zero elsewhere. -/
@[expose] public noncomputable def extendByZero {σ ι : Type*} [Fintype σ] (e : σ ↪ ι)
    (z : σ → ℝ) (i : ι) : ℝ := by classical exact ∑ j, if e j = i then z j else 0

public theorem extend_at {σ ι : Type*} [Fintype σ] (e : σ ↪ ι) (z : σ → ℝ) (j : σ) :
    extendByZero e z (e j) = z j := by classical simp [extendByZero]

public theorem extend_out {σ ι : Type*} [Fintype σ] (e : σ ↪ ι) (z : σ → ℝ)
    (i : ι) (hi : i ∉ range e) : extendByZero e z i = 0 := by
  classical
  have h (j : σ) : e j ≠ i := fun h => hi ⟨j,h⟩
  simp [extendByZero, h]

public theorem extend_sum {σ ι : Type*} [Fintype σ] [Fintype ι] (e : σ ↪ ι) (z : σ → ℝ) :
    ∑ i, extendByZero e z i = ∑ j, z j := by
  classical
  unfold extendByZero
  rw [Finset.sum_comm]
  simp

private theorem extend_mixed {σ ι : Type*} [Fintype σ] [Fintype ι] (e : σ ↪ ι)
    (z : σ → ℝ) (hz : IsMixed z) : IsMixed (extendByZero e z) := by
  refine ⟨fun i => ?_, (extend_sum e z).trans hz.2⟩
  by_cases hi : i ∈ range e
  · obtain ⟨j,rfl⟩ := hi; rw [extend_at]; exact hz.1 _
  · rw [extend_out _ _ _ hi]

public theorem extend_payoffs {σ ι κ : Type*} [Fintype σ] [Fintype ι]
    (e : σ ↪ ι) (G : Matrix ι κ ℝ) (z : σ → ℝ) :
    extendByZero e z ᵥ* G = z ᵥ* (G.submatrix e id) := by
  classical
  ext k
  change ∑ i, (∑ j, if e j = i then z j else 0) * G i k = ∑ j, z j * G (e j) k
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Any enumeration of the positive support of an extreme optimum yields a
nonsingular system on the same support, built using distinct tight columns
of the original game. -/
public theorem support_active_system {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ℕ}
    (e : Fin (b+1) ↪ ι) (G : Matrix ι κ ℝ) (x : ι → ℝ) (v : ℝ)
    (henum : range e = {i | 0 < x i})
    (hx : IsMixed x) (hg : RowGuarantee G x v)
    (hmax : ∀ y w, IsMixed y → RowGuarantee G y w → w ≤ v)
    (hext : ∀ u w, IsMixed u → RowGuarantee G u v → IsMixed w → RowGuarantee G w v →
      (∀ i, x i = (u i + w i)/2) → u = w) :
    ∃ f : Fin (b+1) ↪ κ, (∀ i, (x ᵥ* G) (f i) = v) ∧
      (activeMatrix (Matrix.of fun i j => G (e j) (f i))).det ≠ 0 := by
  classical
  let z : Fin (b+1) → ℝ := x ∘ e
  let H := G.submatrix e id
  have he : extendByZero e z = x := by
    ext i
    by_cases hi : i ∈ range e
    · obtain ⟨j,rfl⟩ := hi; exact extend_at _ _ _
    · rw [extend_out _ _ _ hi]
      rw [henum] at hi
      exact le_antisymm (hx.1 i) (le_of_not_gt hi)
  have hg' : x ᵥ* G = z ᵥ* H := he ▸ extend_payoffs e G z
  have hz : IsMixed z := ⟨fun i => hx.1 _, (extend_sum e z).symm.trans (he ▸ hx.2)⟩
  have hpos (j : Fin (b+1)) : 0 < z j := by
    have hh : e j ∈ range e := ⟨j,rfl⟩
    rwa [henum] at hh
  have hgu (y : Fin (b+1) → ℝ) (w : ℝ) (h : RowGuarantee H y w) :
      RowGuarantee G (extendByZero e y) w := by
    intro j; rw [extend_payoffs]; exact h j
  obtain ⟨f,hf,hd⟩ := full_support_active_system H z v hz hpos
    (fun j => by rw [← hg']; exact hg j)
    (fun y w hy hh => hmax _ w (extend_mixed e y hy) (hgu y w hh))
    (fun u w hu h1 hw h2 havg => by
      have h := hext _ _ (extend_mixed e u hu) (hgu _ _ h1)
        (extend_mixed e w hw) (hgu _ _ h2) (fun i => by
          by_cases hi : i ∈ range e
          · obtain ⟨j,rfl⟩ := hi; rw [extend_at, extend_at]; exact havg j
          · rw [extend_out _ _ _ hi, extend_out _ _ _ hi, ← he, extend_out _ _ _ hi]; norm_num)
      ext j
      simpa only [extend_at] using congrFun h (e j))
  exact ⟨f, fun i => (congrFun hg' (f i)).trans (hf i), hd⟩

end Patience.Upper
