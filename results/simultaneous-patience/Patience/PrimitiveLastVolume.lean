module
public import Patience.PrimitiveLastVolumePhysical
public import Patience.PrimitiveLastVolumeTails

/-! # Near-Hadamard volume in the actual three-stage draw (§4) -/
open Real Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive
open FiniteLaw

/-- Near-optimal volume for the actual first h columns. Both the volume and
the nonzero determinant concern the same integer experiment as primitivity.
The two-logarithm error is explicit and independent of the matrix entries. -/
public theorem last_volume_probability {h s t L q r : ℕ} (hh : 0<h) (he : s+t+L=h)
    (hq : 0<q) (S : Fin h → Fin s → Bool) (horth : (signs S)ᵀ*signs S=(h:ℝ) • 1)
    (hz : (signs S)ᵀ*ones h s=0) (small : 16*(r:ℝ)^2 ≤ (q:ℝ)^2*h)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (budget : 2*u*h+4*log h ≤ ((r+1:ℕ):ℝ)*log 2)
    {A B : ℝ} (ha : 0≤A) (hr : (r:ℝ)≤A*log (2*(h:ℝ)))
    (ht : ((t+L:ℕ):ℝ)≤B*log (2*(h:ℝ))) :
    (experiment (s:=s) (t:=t) (f:=L+1) hh u hu hu').prob (fun x =>
      (lastIntegerHead q S x).det=0 ∨ log |((lastIntegerHead q S x).det:ℝ)| <
        Upper.phi q h-(20*A/log 2+3*B)*log (2*(h:ℝ))*log (2*(h:ℝ)*q)) ≤
      2/(h:ℝ)^3 + (1/2:ℝ)^L + (L:ℝ)*((h:ℝ)⁻¹)^20 := by
  classical
  let μ := experiment (s:=s) (t:=t) (f:=L+1) hh u hu hu'
  let sparse := fun x : Draw h s t (L+1) =>
    let P := (-(√h)⁻¹) • ((signs S)ᵀ*firstBlock q S x)
    P.det=0 ∨ log |P.det| < s*log (q*√h/2)-20*r
  let bi := fun j : Fin t => lastTube (f:=L+1) q S (.inr (.inl j))
  let wi := fun j : Fin L => lastTube (t:=t) q S (.inr (.inr j.castSucc))
  let E : Unit ⊕ (Fin t ⊕ Fin L) → Draw h s t (L+1) → Prop := Sum.elim (fun _ => sparse) (Sum.elim bi wi)
  have hsp : μ.prob sparse ≤ 2/(h:ℝ)^3 := firstBlock_loss_polynomial hh (by omega) hq S horth hz r small u hu hu' budget
  have hbi : (∑ j, μ.prob (bi j)) ≤ (1/2:ℝ)^L :=
    (Finset.sum_le_sum (fun j _ => last_binary_tube (q:=q) (f:=L+1) hh S u hu hu' j (by omega))).trans (last_binary_sum he)
  have hwi : (∑ j, μ.prob (wi j)) ≤ (L:ℝ)*((h:ℝ)⁻¹)^20 :=
    (Finset.sum_le_sum (fun (j : Fin L) _ => last_wide_tube (t:=t) (q:=q) hh S u hu hu' j.castSucc (by simp; omega))).trans (last_wide_sum hh he)
  refine (union_bound μ Finset.univ E _ ?_).trans ?_
  · intro x hx
    by_cases hs : sparse x
    · exact ⟨.inl (),Finset.mem_univ _,hs⟩
    by_cases hbin : ∃ j, bi j x
    · obtain ⟨j,hj⟩ := hbin; exact ⟨.inr (.inl j),Finset.mem_univ _,hj⟩
    by_cases hwide : ∃ j, wi j x
    · obtain ⟨j,hj⟩ := hwide; exact ⟨.inr (.inr j),Finset.mem_univ _,hj⟩
    exfalso
    simp only [sparse,not_or,not_lt] at hs
    have hd := last_volume_physical hh he S x hs.1 hs.2 (fun j hj => hbin ⟨j,hj⟩) (fun j hj => hwide ⟨j,hj⟩)
    have hl := last_volume_loss_uniform hh hq ha hr ht
    exact hx.elim hd.1 (not_lt.mpr ((sub_le_sub_left hl _).trans hd.2))
  · simp only [Fintype.sum_sum_type,E,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    linarith only [hsp,hbi,hwi]

end Patience.Primitive
