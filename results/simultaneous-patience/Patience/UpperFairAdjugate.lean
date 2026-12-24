module
public import Patience.UpperFairDenom
public import Patience.UpperSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One adjugate controls both denominators -/
open Matrix Module Submodule Set
open scoped BigOperators Matrix
namespace Patience.Fair

public theorem kernel_line_of_rank {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : A.rank=n)
    {v : Fin (n+1) → ℝ} (hv : A *ᵥ v=0) (hn : v≠0) :
    ∀ z, A *ᵥ z=0 → ∃ t : ℝ, z=t • v := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [A.finrank_range_mulVecLin,hA] at h
  have hk : finrank ℝ A.mulVecLin.ker = 1 := by simpa using h
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hk (show v ∈ A.mulVecLin.ker from hv) hn
  intro z hz
  have hz' : z ∈ A.mulVecLin.ker := hz
  rw [he,mem_span_singleton] at hz'; exact hz'.imp fun _ h => h.symm

private theorem adj_ne_zero_of_kernel {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (x y : Fin (n+1) → ℝ) (hx : x ᵥ* A=0) (hx0 : x≠0) (hy0 : y≠0)
    (hker : ∀ z, A *ᵥ z=0 → ∃ t : ℝ, z=t • y) : A.adjugate ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j,x j ≠ 0 := Function.ne_iff.mp hx0
  obtain ⟨i,hi⟩ : ∃ i,y i ≠ 0 := Function.ne_iff.mp hy0
  have hn : (A.updateRow j (Pi.single i 1)).det ≠ 0 := by
    apply nonsingular_iff_det_ne_zero.mp <| Nonsingular.of_linearIndependent_col ?_
    apply Matrix.mulVec_injective_iff.mp
    intro u w huw
    let z := u-w
    have hz : A.updateRow j (Pi.single i 1) *ᵥ z = 0 := by simp only [z,mulVec_sub,huw,sub_self]
    rw [updateRow_mulVec,single_one_dotProduct] at hz
    have hzi : z i = 0 := by simpa using congrFun hz j
    have hrest (l) (hl : l≠j) : (A *ᵥ z) l=0 := by simpa [hl] using congrFun hz l
    have hdot : x ⬝ᵥ (A *ᵥ z)=0 := by rw [dotProduct_mulVec,hx,zero_dotProduct]
    have hzj : (A *ᵥ z) j=0 := by
      change ∑ l,x l*(A *ᵥ z) l=0 at hdot
      rw [Fintype.sum_eq_single j (fun l hl => by rw [hrest l hl,mul_zero])] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hj
    obtain ⟨t,ht⟩ := hker z (funext fun l => by by_cases hl : l=j; exact hl ▸ hzj; exact hrest l hl)
    have ht0 : t=0 := (mul_eq_zero.mp ((congrFun ht i).symm.trans hzi)).resolve_right hi
    exact sub_eq_zero.mp (show z=0 by rw [ht,ht0,zero_smul])
  intro h; apply hn; rw [← Matrix.adjugate_apply,h]; rfl

/-- Rank N-1 and the two normalized kernel vectors suffice; rank-one
factorization, integrality of its scalar, and the minor bounds are all
deduced rather than certificate hypotheses. -/
public theorem kernel_denominator_product {n : ℕ} (B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (q : ℝ) (hq : 0 ≤ q) (hB : ∀ i j, |(B i j : ℝ)| ≤ q)
    (x y : Fin (n+1) → ℝ) (T : Finset (Fin (n+1)))
    (hx : ∑ j, x j=1) (hy : ∑ i ∈ T, y i=1)
    (rank : (B.map (fun z : ℤ => (z:ℝ))).rank=n)
    (hL : x ᵥ* B.map (fun z : ℤ => (z:ℝ))=0) (hR : B.map (fun z : ℤ => (z:ℝ)) *ᵥ y=0) :
    ∃ dx dy : ℤ, 0<dx ∧ 0<dy ∧ (∀ a : ℤ, a ∈ clearing x ↔ dx ∣ a) ∧
      (∀ a : ℤ, a ∈ clearing y ↔ dy ∣ a) ∧
      (dx:ℝ)*(dy:ℝ) ≤ ((n:ℝ)+1)^2*(q*Real.sqrt n)^n := by
  classical
  let A := B.map (fun z : ℤ => (z:ℝ))
  have hx0 : x ≠ 0 := by intro he; simp [he] at hx
  have hy0 : y ≠ 0 := by intro he; simp [he] at hy
  have kr := kernel_line_of_rank A rank hR hy0
  have kl := kernel_line_of_rank Aᵀ (by rwa [rank_transpose]) (by simpa only [mulVec_transpose] using hL) hx0
  have hn := adj_ne_zero_of_kernel A x y hL hx0 hy0 kr
  have hdet : A.det=0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy0
    exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hR (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
  have hLc (i : Fin (n+1)) : ∃ r : ℝ,A.adjugate.row i=r • x := by
    apply kl; rw [mulVec_transpose]
    have he := congrArg (fun C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => C.row i) (A.adjugate_mul)
    rw [hdet,zero_smul] at he; exact he
  have hRc (j : Fin (n+1)) : ∃ s : ℝ,A.adjugate.col j=s • y := by
    apply kr
    have he := congrArg (fun C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => C.col j) (A.mul_adjugate)
    rw [hdet,zero_smul] at he; exact he
  choose r hr using hLc
  choose s hs using hRc
  let c := ∑ j,s j
  have hrow (i j) : A.adjugate i j=r i*x j := congrFun (hr i) j
  have hcol (i j) : A.adjugate i j=s j*y i := congrFun (hs j) i
  have hr' (i) : r i = c*y i := by
    calc r i = ∑ j,r i*x j := by rw [← Finset.mul_sum,hx,mul_one]
         _ = ∑ j,s j*y i := Finset.sum_congr rfl fun j _ => (hrow i j).symm.trans (hcol i j)
         _ = _ := by rw [← Finset.sum_mul]
  have hf (i j) : (B.adjugate i j : ℝ)=c*y i*x j := by
    have hmap : B.adjugate.map (fun z : ℤ => (z:ℝ)) = A.adjugate := (Int.castRingHom ℝ).map_adjugate B
    exact (congrFun (congrFun hmap i) j).trans ((hrow i j).trans (by rw [hr']))
  have hcn : c ≠ 0 := by
    intro hc; apply hn; ext i j; simp [hrow,hr',hc]
  obtain ⟨dx,dy,t,hdx,hdy,hxd,hyd,ht,hdvd⟩ := rankOne_denominator_product B.adjugate x y T hx hy c hcn hf
  have hc' : c = ∑ i ∈ T, ∑ j, (B.adjugate i j : ℝ) := by
    simp only [hf,← Finset.mul_sum,hx,mul_one,hy]
  have hbound : |c| ≤ ((n:ℝ)+1)^2*(q*Real.sqrt n)^n := by
    rw [hc']
    calc
      _ ≤ ∑ i ∈ T, |∑ j, (B.adjugate i j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ T, ∑ _ : Fin (n+1), (q*Real.sqrt n)^n :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_adjugate_entry_le B q hq hB i j)
      _ ≤ ∑ _ : Fin (n+1), ∑ _ : Fin (n+1), (q*Real.sqrt n)^n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  refine ⟨dx,dy,hdx,hdy,hxd,hyd,?_⟩
  apply le_trans _ hbound
  have htn : t≠0 := by intro h; apply hcn; rw [← ht,h,Int.cast_zero]
  have hdiv : dx*dy ≤ |t| := Int.le_of_dvd (abs_pos.mpr htn) (by rcases le_or_gt 0 t with ht | ht; rwa [abs_of_nonneg ht]; rwa [abs_of_neg ht,dvd_neg])
  rw [← ht,← Int.cast_abs]; exact_mod_cast hdiv

end Patience.Fair
