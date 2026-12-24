module
public import Patience.EqualizerBimatrix
public import Patience.UpperBound
/-! # Vertices of the two independent best-reply polytopes -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Bimatrix
variable {ι κ : Type*} [Fintype ι]
/-- Preserve all formerly used opposing best replies and do not enlarge
the support of the distribution being replaced. -/
@[expose] public def Face (P : Matrix ι κ ℝ) (old : ι → ℝ) (other : κ → ℝ)
    (j₀ : κ) (z : ι → ℝ) : Prop := IsMixed z ∧ (∀ i,old i=0 → z i=0) ∧
    (∀ j,(z ᵥ* P) j ≤ (z ᵥ* P) j₀) ∧
    (∀ j,0<other j → (z ᵥ* P) j=(z ᵥ* P) j₀)

public theorem face_compact (P : Matrix ι κ ℝ) (old : ι → ℝ) (other : κ → ℝ) (j₀ : κ) :
    IsCompact {z | Face P old other j₀ z} := by
  have c (j : κ) : Continuous (fun z : ι → ℝ => (z ᵥ* P) j) := by
    change Continuous (fun z : ι → ℝ => ∑ i,z i*P i j)
    fun_prop
  have eq : {z | Face P old other j₀ z} = {z | IsMixed z} ∩
    ((⋂ i, ⋂ (_ : old i=0), {z : ι → ℝ | z i=0}) ∩
     (⋂ j, {z : ι → ℝ | (z ᵥ* P) j≤(z ᵥ* P) j₀}) ∩
     (⋂ j, ⋂ (_ : 0<other j), {z : ι → ℝ | (z ᵥ* P) j=(z ᵥ* P) j₀})) := by
    ext z; simp only [Face,mem_ofPred_eq,mem_inter_iff,mem_iInter,and_assoc]
  rw [eq]
  exact isCompact_isMixed.inter_right
    (((isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const).inter
      (isClosed_iInter fun j => isClosed_le (c j) (c j₀))).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (c j) (c j₀)))

public theorem extreme_face (P : Matrix ι κ ℝ) (old : ι → ℝ) (other : κ → ℝ) (j₀ : κ)
    (h : Face P old other j₀ old) : ∃ x, Face P old other j₀ x ∧
      ∀ u w, Face P old other j₀ u → Face P old other j₀ w →
        (∀ i,x i=(u i+w i)/2) → u=w := by
  let f (w : ι → ℝ) := ∑ i,w i^2
  obtain ⟨x,hx,hm⟩ := (face_compact P old other j₀).exists_isMaxOn ⟨old,h⟩ (f:=f) (by dsimp [f]; fun_prop)
  refine ⟨x,hx,fun u w hu hw havg => ?_⟩
  have hid : ∑ i,(u i-w i)^2=2*f u+2*f w-4*f x := by
    simp only [f,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [havg]; ring
  have h0 : (∑ i,(u i-w i)^2)=0 :=
    le_antisymm (by have h₁ : f u≤f x := hm hu; have h₂ : f w≤f x := hm hw; linarith only [hid,h₁,h₂]) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext i; have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i∈(Finset.univ:Finset ι)) =>
    sq_nonneg (u i-w i)).mp h0 i (Finset.mem_univ i)
  nlinarith
end Patience.Bimatrix
