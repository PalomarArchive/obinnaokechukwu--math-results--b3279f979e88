module
public import Patience.UpperFairVertex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-! # Completing a positive circuit from the tight columns -/
open Matrix Module Set Submodule
open scoped Matrix BigOperators
namespace Patience.Fair

private theorem extend_mul {α β σ : Type*} [Fintype σ] [Fintype α] (A : Matrix β α ℝ)
    (e : σ ↪ α) (z : σ → ℝ) : A *ᵥ Upper.extendByZero e z = A.submatrix id e *ᵥ z := by
  rw [← vecMul_transpose,← vecMul_transpose (A.submatrix id e)]
  exact Upper.extend_payoffs e Aᵀ z

private theorem total_restrict {α σ : Type*} [Fintype α] [Fintype σ] (e : σ ↪ α)
    (b : α → ℝ) (h : ∀ i,i ∉ range e → b i=0) : Upper.extendByZero e (b ∘ e)=b := by
  funext j; by_cases hj : j ∈ range e
  · obtain ⟨i,rfl⟩ := hj; exact Upper.extend_at _ _ _
  · rw [Upper.extend_out e _ j hj,h j hj]

/-- An extreme normalized nonnegative relation becomes a line on its support;
removing any positive pivot gives independent columns. -/
public theorem independent_except_pivot {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    (b : α → ℝ) (hb : IsMixed b) (hAb : A *ᵥ b=0)
    (he : MidExtreme {t | IsMixed t ∧ A *ᵥ t=0} b) (p : α) (hp : b p≠0) :
    LinearIndepOn ℝ A.col {i | b i≠0 ∧ i≠p} := by
  classical
  let S := {i | b i≠0 ∧ i≠p}
  let e : S ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  change LinearIndependent ℝ (A.submatrix id e).col
  apply Matrix.mulVec_injective_iff.mp
  intro u w hh
  let z := Upper.extendByZero e (u-w)
  have h := extreme_relation_line A b hb hAb he z (by
    rw [show A *ᵥ z = A.submatrix id e *ᵥ (u-w) from extend_mul A e _,mulVec_sub,hh,sub_self])
    (fun i hi => Upper.extend_out _ _ _ (by rintro ⟨j,hj⟩; exact j.property.1 (show b (e j)=0 by rw [hj,hi])))
  have zp : z p=0 := Upper.extend_out _ _ _ (by rintro ⟨j,hj⟩; exact j.property.2 hj)
  have ht := (congrFun h p).symm.trans zp
  have ht0 : (∑ i,z i)=0 := (mul_eq_zero.mp ht).resolve_right hp
  rw [ht0,zero_smul] at h
  exact sub_eq_zero.mp (funext fun j => (Upper.extend_at e _ j).symm.trans (congrFun h (e j)))

/-- A rank-n system with n+1 rows and a positive relation has a square
subsystem of the same rank containing an entire normalized nonnegative
relation. The selected columns are distinct members of the given family. -/
public theorem complete_positive_circuit {α : Type*} [Fintype α] {n : ℕ}
    (A : Matrix (Fin (n+1)) α ℝ) (hr : A.rank=n)
    (z : α → ℝ) (hz : IsMixed z) (hAz : A *ᵥ z=0) :
    ∃ e : Fin (n+1) ↪ α, (A.submatrix id e).rank=n ∧
      ∃ b, IsMixed b ∧ A.submatrix id e *ᵥ b=0 := by
  classical
  obtain ⟨b,hb,hAb,he⟩ := exists_extreme_relation A z hz hAz
  obtain ⟨p,hp⟩ : ∃ i,b i≠0 := by by_contra! h; simpa [h] using hb.2
  let S := {i | b i≠0 ∧ i≠p}
  have hS : LinearIndepOn ℝ A.col S := independent_except_pivot A b hb hAb he p hp
  obtain ⟨K,_,hSK,hspan,hK⟩ := exists_linearIndepOn_extension hS (subset_univ S)
  have hspan' : span ℝ (A.col '' K) = span ℝ (range A.col) := le_antisymm
    (span_mono (image_subset_range _ _)) (span_le.mpr (by rwa [image_univ] at hspan))
  let inc : K ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have hk : Fintype.card K=n := by
    have hh := finrank_span_eq_card hK
    have hki : range (fun k : K => A.col k.val) = A.col '' K := by ext v; simp
    change finrank ℝ (span ℝ (range (fun k : K => A.col k.val))) = _ at hh
    rw [hki,hspan',A.finrank_span_range_col,hr] at hh
    exact hh.symm
  have hpk : p ∉ K := by
    intro hpk
    have hzero : ∀ i,i ∉ range inc → b i=0 := by
      intro i hi; by_contra hn; apply hi; refine ⟨⟨i,?_⟩,rfl⟩
      by_cases hij : i=p
      · rwa [hij]
      · exact hSK ⟨hn,hij⟩
    have hext := total_restrict inc b hzero
    have hz' : A.submatrix id inc *ᵥ (b ∘ inc)=0 := (extend_mul A inc _).symm.trans (by rw [hext,hAb])
    have hbi : b ∘ inc=0 := (Matrix.mulVec_injective_iff (M := A.submatrix id inc)).mpr hK
      (hz'.trans (mulVec_zero _).symm)
    exact hp (congrFun hbi ⟨p,hpk⟩)
  let E := (Fintype.equivFinOfCardEq hk).symm
  let e : Fin (n+1) ↪ α := ⟨Fin.cons p (fun j => inc (E j)), by
    apply Fin.cons_injective_of_injective _ (inc.injective.comp E.injective)
    rintro ⟨i,h⟩; exact hpk (h ▸ (E i).property)⟩
  have hle : range A.col ⊆ span ℝ (range (A.submatrix id e).col) := by
    rw [← span_le,← hspan',span_le]
    rintro _ ⟨j,hj,rfl⟩; apply subset_span
    exact ⟨(E.symm ⟨j,hj⟩).succ, by change A.col (inc (E (E.symm ⟨j,hj⟩))) = A.col j; simp [inc]⟩
  have hsp : span ℝ (range (A.submatrix id e).col) = span ℝ (range A.col) := le_antisymm
    (span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨e i,rfl⟩)) (span_le.mpr hle)
  have hrB : (A.submatrix id e).rank = n := by
    rw [← finrank_span_range_col,hsp,A.finrank_span_range_col,hr]
  have hext := total_restrict e b (fun i hi => by
    by_contra hn; apply hi; by_cases hp' : i=p
    · exact ⟨0,by simpa [e] using hp'.symm⟩
    · let v : K := ⟨i,hSK ⟨hn,hp'⟩⟩
      exact ⟨(E.symm v).succ,by change inc (E (E.symm v))=i; simp [inc,v]⟩)
  refine ⟨e,hrB,b ∘ e,⟨fun j => hb.1 _,?_⟩,?_⟩
  · exact (Upper.extend_sum e _).symm.trans (by rw [hext,hb.2])
  · exact (extend_mul A e _).symm.trans (by rw [hext,hAb])

end Patience.Fair
