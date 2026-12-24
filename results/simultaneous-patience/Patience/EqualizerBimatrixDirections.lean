module
public import Patience.EqualizerBimatrixFace
/-! # The active directions at a vertex preserving best replies -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Moving equally on each active opposing action preserves all old
support equalities. This replaces zero-sum optimality in the vertex proof. -/
public theorem face_direction_zero (P : Matrix ι κ ℝ) (old : ι → ℝ) (other : κ → ℝ)
    (j₀ : κ) (x : ι → ℝ) (hf : Face P old other j₀ x)
    (hext : ∀ u w, Face P old other j₀ u → Face P old other j₀ w →
      (∀ i,x i=(u i+w i)/2) → u=w)
    (h : ι → ℝ) (t : ℝ) (hsum : ∑ i,h i=0) (hsupp : ∀ i,x i=0 → h i=0)
    (htight : ∀ j,(x ᵥ* P) j=(x ᵥ* P) j₀ → (h ᵥ* P) j=t) : h=0 ∧ t=0 := by
  obtain ⟨a,ha,hc⟩ := Upper.exists_step_slacks x h hf.1.1 hsupp
  obtain ⟨b,hb,hp⟩ := Upper.exists_step_slacks (fun j => (x ᵥ* P) j₀-(x ᵥ* P) j)
    (fun j => (h ᵥ* P) j-t) (fun j => sub_nonneg.mpr (hf.2.2.1 j))
    (fun j hj => sub_eq_zero.mpr (htight j (sub_eq_zero.mp hj).symm))
  let d := min a b
  have hd : 0<d := lt_min ha hb
  have dir (e : ℝ) (he : |e|≤d) : Face P old other j₀ (x+e • h) := by
    have hc' (i : ι) : |e*h i|≤x i := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (he.trans (min_le_left _ _)) (abs_nonneg _)).trans (hc i)
    have hp' (j : κ) : |e*((h ᵥ* P) j-t)|≤(x ᵥ* P) j₀-(x ᵥ* P) j := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (he.trans (min_le_right _ _)) (abs_nonneg _)).trans (hp j)
    have pcalc (j : κ) : ((x+e • h) ᵥ* P) j=(x ᵥ* P) j+e*(h ᵥ* P) j := by
      simp [add_vecMul,smul_vecMul]
    refine ⟨⟨fun i => by change 0≤x i+e*h i; linarith [(abs_le.mp (hc' i)).1],?_⟩,?_,?_,?_⟩
    · change (∑ i,(x i+e*h i))=1; rw [Finset.sum_add_distrib,←Finset.mul_sum,hsum,hf.1.2]; ring
    · intro i hi; have hz := hf.2.1 i hi; simp [hz,hsupp i hz]
    · intro j; rw [pcalc,pcalc,htight j₀ rfl]; linarith [(abs_le.mp (hp' j)).2]
    · intro j hj; have ht := hf.2.2.2 j hj; rw [pcalc,pcalc,ht,htight j ht,htight j₀ rfl]
  have hh := hext _ _ (dir d (by rw [abs_of_pos hd])) (dir (-d) (by rw [abs_neg,abs_of_pos hd]))
    (fun i => by change x i=(x i+d*h i+(x i+-d*h i))/2; ring)
  have hz : h=0 := by
    funext i; have he := congrFun hh i
    change x i+d*h i=x i+(-d)*h i at he
    exact (mul_eq_zero.mp (by linarith : d*h i=0)).resolve_left hd.ne'
  exact ⟨hz,by simpa [hz] using (htight j₀ rfl).symm⟩
end Patience.Bimatrix
