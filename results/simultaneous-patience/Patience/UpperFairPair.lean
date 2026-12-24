module
public import Patience.UpperFairTight
public import Patience.UpperFairAdjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing a row vertex with a jointly bounded opposing column -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair

private theorem embed_mul {α β σ : Type*} [Fintype σ] [Fintype α] (A : Matrix β α ℝ)
    (e : σ ↪ α) (z : σ → ℝ) : A *ᵥ Upper.extendByZero e z = A.submatrix id e *ᵥ z := by
  rw [← vecMul_transpose,← vecMul_transpose (A.submatrix id e)]
  exact Upper.extend_payoffs e Aᵀ z

/-- For an arbitrary extreme row at zero value of the signed game,
select actual tight columns and recover a feasible opponent from its
positive relation. The row may still require mixing for absorption. -/
public theorem vertex_opponent {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (q : ℝ) (hq : 1 ≤ q) (hM : ∀ i j, |(M i j : ℝ)| ≤ q)
    (x : Fin (n+1) → ℝ) (hx : x ∈ rowFace (M.map (fun z : ℤ => (z:ℝ))))
    (he : MidExtreme (rowFace (M.map (fun z : ℤ => (z:ℝ)))) x)
    (o : Fin (n+1) → ℝ) (ho : IsMixed o) (hc : ColGuarantee (M.map (fun z : ℤ => (z:ℝ))) o 0) :
    ∃ y dx dy, IsMixed y ∧ ColGuarantee (M.map (fun z : ℤ => (z:ℝ))) y 0 ∧
      0<dx ∧ 0<dy ∧ dx ∈ clearing x ∧ dy ∈ clearing y ∧
      (dx:ℝ)*(dy:ℝ) ≤ ((n:ℝ)+1)^2*(q*Real.sqrt n)^n := by
  classical
  let A := M.map (fun z : ℤ => (z:ℝ))
  let D := augment A
  let H := tightMatrix A x
  obtain ⟨b,hb,hHb⟩ := tight_has_relation A x hx o ho hc
  have hRank := tight_rank A x hx (fun u v hu hgu => guarantee_le hu ho hgu hc) he
  obtain ⟨f,hf,c,hcMix,hc0⟩ := complete_positive_circuit H hRank b hb hHb
  let e := f.trans (⟨Subtype.val,Subtype.val_injective⟩ : Tight A x ↪ _)
  let B := (augment M).submatrix id e
  have heq : B.map (fun z : ℤ => (z:ℝ)) = H.submatrix id f := by
    ext i j
    change ((Sum.elim (M i) (fun l => if i=l then 1 else 0) (e j) : ℤ):ℝ)=
      Sum.elim (A i) (fun l => if i=l then 1 else 0) (e j)
    cases e j <;> simp [A,apply_ite]
  have hBB (i j) : |(B i j : ℝ)| ≤ q := by
    change |((Sum.elim (M i) (fun l => if i=l then 1 else 0) (e j) : ℤ):ℝ)| ≤ q
    cases e j with
    | inl j => exact hM i j
    | inr l => by_cases hl : i=l <;> simp [hl] <;> linarith
  let z := Upper.extendByZero e c
  have hzpos (j) : 0 ≤ z j := by
    by_cases hj : j ∈ range e
    · obtain ⟨k,rfl⟩ := hj; change 0 ≤ Upper.extendByZero e c (e k); rw [Upper.extend_at]; exact hcMix.1 k
    · rw [show z j=0 from Upper.extend_out e c j hj]
  have hDz : D *ᵥ z=0 := (embed_mul D e c).trans hc0
  let w := z ∘ Sum.inl
  let s := ∑ i,w i
  have hrel : A *ᵥ w + z ∘ Sum.inr=0 := (augment_mul A z).symm.trans hDz
  have hs : 0<s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => hzpos _) ?_
    intro he0
    have hw0 : w=0 := funext fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
      hzpos (Sum.inl j))).mp he0.symm i (Finset.mem_univ i)
    rw [hw0,mulVec_zero,zero_add] at hrel
    have hz0 : z=0 := by funext j; cases j with
                              | inl j => exact congrFun hw0 j
                              | inr j => exact congrFun hrel j
    have htotal : (∑ j,z j)=1 := (Upper.extend_sum e c).trans hcMix.2
    simp [hz0] at htotal
  let T := Finset.univ.filter (fun i => (e i).isLeft)
  have hfin : ∑ i ∈ T,c i = s := by
    let a (j : Fin (n+1) ⊕ Fin (n+1)) := if j.isLeft then z j else 0
    have hsum : ∑ i,a (e i) = ∑ j,a j := Fintype.sum_of_injective e e.injective _ _ (fun j hj => by
      simp [a,z,Upper.extend_out e c j hj]) (fun _ => rfl)
    simp only [a,z,Upper.extend_at] at hsum
    rw [Fintype.sum_sum_type] at hsum
    simpa [T,Finset.sum_filter,s,w,z,a] using hsum
  let c' := s⁻¹ • c
  have hnorm : ∑ i ∈ T,c' i = 1 := by
    change ∑ i ∈ T,s⁻¹*c i=1; rw [←Finset.mul_sum,hfin,inv_mul_cancel₀ hs.ne']
  obtain ⟨dx,dy,hdx,hdy,hdxc,hdyc,hbd⟩ := kernel_denominator_product B q (by linarith) hBB x c' T hx.1.2 hnorm
    (heq ▸ hf) (by rw [heq]; exact funext fun j => (f j).property)
    (by rw [heq,mulVec_smul,hc0,smul_zero])
  let y := s⁻¹ • w
  have hy : IsMixed y := ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hzpos _),by
    change ∑ i,s⁻¹*w i=1; rw [←Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'⟩
  have hyc : ColGuarantee A y 0 := by
    intro i; rw [show A *ᵥ y=s⁻¹ • (A *ᵥ w) from mulVec_smul _ _ _]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le)
    have h := congrFun hrel i; change (A *ᵥ w) i+z (Sum.inr i)=0 at h
    linarith only [h,hzpos (Sum.inr i)]
  refine ⟨y,dx,dy,hy,hyc,hdx,hdy,(hdxc dx).2 (dvd_refl _),?_,hbd⟩
  intro i
  by_cases hi : Sum.inl i ∈ range e
  · obtain ⟨j,hj⟩ := hi
    have hcy : y i=c' j := by
      change s⁻¹*Upper.extendByZero e c (.inl i)=s⁻¹*c j
      rw [← hj,Upper.extend_at]
    rw [hcy]; exact ((hdyc dy).2 (dvd_refl _) : dy ∈ clearing c') j
  · exact ⟨0,by change (dy:ℝ)*(s⁻¹*Upper.extendByZero e c (.inl i))=(0:ℤ); rw [Upper.extend_out _ _ _ hi]; simp⟩

end Patience.Fair
