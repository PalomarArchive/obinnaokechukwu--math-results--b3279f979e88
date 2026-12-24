module
public import Patience.PrimitiveStages
public import Patience.PrimitiveModular

/-! # Extracting the integer witness in the exact downstream lemma interface -/

namespace Patience.Primitive
open Matrix Rates

/-- Once an actual sample meets the real and all-prime events, extract its unchanged
matrix with exactly 65 wide column labels. No entry is rounded in this extraction. -/
public theorem primitive_witness_of_sample {h q : ℕ} (hr : Room h) (hq : 0<q)
    (S : Fin h → Fin (sparseCount h) → Bool) (x : Draw h (sparseCount h) (binaryCount h) 65)
    (V : ℝ) (hn : (headMatrix (path q S x) h).det ≠ 0)
    (hv : V ≤ Real.log |((headMatrix (path q S x) h).det:ℝ)|)
    (hm : ∀ (p : ℕ) (_ : Fact p.Prime),
      ((headMatrix (path q S x) (h+1)).map (Int.castRingHom (ZMod p))).rank = h) :
    ∃ (B : Matrix (Fin h) (Fin (h+1)) ℤ) (C : Finset (Fin (h+1))),
      C.card≤65 ∧ Finset.univ.gcd (minor B)=1 ∧
      (∀ j∈C, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20) ∧
      (∀ j∉C, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ)) ∧
      (B.submatrix id Fin.castSucc).det ≠ 0 ∧ V ≤ Real.log |((B.submatrix id Fin.castSucc).det:ℝ)| := by
  classical
  let B := headMatrix (path q S x) (h+1)
  have horder := (stage_sizes hr).2.2.2.2
  let f : Fin 65 ↪ Fin (h+1) := ⟨fun j => ⟨sparseCount h + binaryCount h + j.val,by omega⟩,by
    intro a b H; exact Fin.ext (by have := congrArg Fin.val H; dsimp at this; omega)⟩
  let C := Finset.univ.map f
  have he (a : Stages h) (j : Fin (h+1)) (heq : timeOf a = j.val) (i : Fin h) :
      B i j = sampledMatrix q S x i a := by
    change path q S x j.val i = _
    rw [← heq]; exact congrFun (chronological_at _ a) i
  refine ⟨B,C,by simp [C],(primitive_iff_modular_rank B).mpr hm,?_,?_,hn,hv⟩
  · intro j hj i
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hj
    rw [he (.inr (.inr a)) (f a) rfl i]
    exact (sampled_grid hq S x i).2.2 a
  · intro j hj i
    obtain ⟨a,ha⟩ := exists_phase_at (s:=sparseCount h) (t:=binaryCount h) (f:=65)
      (r:=j.val) (by rw [horder]; exact j.isLt)
    rw [he a j ha i]
    rcases a with a|b|c
    · exact (sampled_grid hq S x i).1 a
    · exact (sampled_grid hq S x i).2.1 b
    · exact (hj (Finset.mem_map.mpr ⟨c,Finset.mem_univ _,Fin.ext ha⟩)).elim

end Patience.Primitive
