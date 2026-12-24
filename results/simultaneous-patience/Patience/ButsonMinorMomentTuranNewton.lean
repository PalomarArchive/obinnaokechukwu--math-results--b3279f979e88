module
public import Patience.ButsonMinorMomentTuranNorlund

/-! The actual Newton interpolation representation used in Sós–Turán §8. -/

@[expose] public section
namespace Patience.Sharp
open Polynomial Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The top interpolation coefficient, including the case that the
interpolation happens to have smaller degree. -/
private theorem source_divided_difference_eq_top {S : Finset ι} {v : ι → ℂ}
    (hInj : Set.InjOn v S) (F : ℂ → ℂ) :
    (Lagrange.interpolate S v (F ∘ v)).coeff (S.card-1) =
      ∑ j∈S, Lagrange.nodalWeight S v j * F (v j) := by
  rw [Lagrange.coeff_eq_sum hInj (Lagrange.degree_interpolate_lt _ hInj)]
  apply sum_congr rfl
  intro j hj
  rw [Lagrange.eval_interpolate_at_node _ hInj hj, Lagrange.nodalWeight,
    prod_inv_distrib, div_eq_mul_inv]
  exact mul_comm _ _

private theorem source_interpolate_insert_difference {S : Finset ι} {i : ι}
    (hi : i ∉ S) {v : ι → ℂ} (hInj : Set.InjOn v (insert i S : Finset ι))
    (F : ℂ → ℂ) :
    Lagrange.interpolate (insert i S) v (F ∘ v) =
      Lagrange.interpolate S v (F ∘ v) +
      C (∑ j∈insert i S, Lagrange.nodalWeight (insert i S) v j * F (v j)) *
        Lagrange.nodal S v := by
  let P := Lagrange.interpolate S v (F ∘ v)
  let Q := Lagrange.interpolate (insert i S) v (F ∘ v)
  let W := Lagrange.nodal S v
  have hs : Set.InjOn v S := hInj.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
  have h0 : W.eval (v i) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro j hj he
    exact hi ((hInj (mem_insert_self i S) (mem_insert_of_mem hj) he).symm ▸ hj)
  let b := (F (v i)-P.eval (v i))/(W.eval (v i))
  have hdeg : P.degree < S.card := Lagrange.degree_interpolate_lt _ hs
  have hwdeg : W.degree = S.card := Lagrange.degree_nodal
  have heq : P+C b*W = Q := (Lagrange.eq_interpolate_iff _ hInj).mp <| by
    constructor
    · rw [card_insert_of_notMem hi, Nat.cast_withBot]
      have hdeg' : (P+C b*W).degree ≤ S.card := by
        refine degree_add_le_of_degree_le hdeg.le ?_
        rw [hwdeg.symm]
        by_cases h : b=0
        · simp [h]
        · rw [degree_mul,degree_C h,zero_add]
      rw [Nat.cast_withBot] at hdeg'
      exact hdeg'.trans_lt (by norm_cast; omega)
    · intro j hj
      simp only [Function.comp_apply, eval_add, eval_mul, eval_C]
      rcases mem_insert.mp hj with rfl | hj
      · dsimp only [b]
        rw [div_mul_cancel₀ _ h0]
        ring
      · have hj0 : W.eval (v j) = 0 := Lagrange.eval_nodal_at_node hj
        rw [hj0,mul_zero,add_zero]
        exact Lagrange.eval_interpolate_at_node _ hs hj
  have hb : b = ∑ j∈insert i S, Lagrange.nodalWeight (insert i S) v j * F (v j) := by
    have hh := source_divided_difference_eq_top hInj F
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel] at hh
    change Q.coeff S.card = _ at hh
    rw [← heq, coeff_add, coeff_C_mul, coeff_eq_zero_of_degree_lt hdeg] at hh
    have hco : W.coeff S.card = 1 := by
      rw [← Lagrange.natDegree_nodal (s:=S) (v:=v), ← leadingCoeff]
      exact Lagrange.nodal_monic
    simpa only [hco,mul_one,zero_add] using hh
  change Q = P + C _ * W
  simpa only [hb] using heq.symm

/-- Newton's expansion uses exactly the successive divided differences
at the ordered prefixes, with the corresponding prefix products. -/
theorem source_turan_newton_polynomial {l : ℕ} (v : ℕ → ℂ)
    (hInj : Set.InjOn v (range l : Finset ℕ)) (F : ℂ → ℂ) :
    Lagrange.interpolate (range l) v (F ∘ v) =
      ∑ k∈range l, C (∑ j∈range (k+1),
        Lagrange.nodalWeight (range (k+1)) v j*F (v j)) *
          Lagrange.nodal (range k) v := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hprev : Set.InjOn v (range l : Finset ℕ) :=
      hInj.mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ l)))
    have hnew : l ∉ range l := notMem_range_self
    have hrange : range (l+1) = insert l (range l) := by
      ext j
      simp only [mem_range,mem_insert]
      omega
    have hInj' : Set.InjOn v (insert l (range l) : Finset ℕ) := by
      rwa [← hrange]
    rw [sum_range_succ]
    conv_lhs => rw [hrange,source_interpolate_insert_difference hnew hInj' F,
      ← hrange,ih hprev]

end
end Patience.Sharp
end
