module
public import Patience.PrimitiveLastRankCoupling
public import Patience.PrimitiveModular
import Mathlib.Logic.Equiv.Set
/-! # One pivot over a prime field, with all other coordinates fixed -/
open Matrix Set Finset
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw
public theorem pivot_atom {p h : ℕ} [Fact p.Prime] (w : Fin h → ZMod p) (hw : w≠0)
    (μ : FiniteLaw (ZMod p)) (c : ℝ) (hc : 0≤c) (hd : ∀ a,μ.weight a≤c) (b : ZMod p) :
    (independent (fun _ : Fin h => μ)).prob (fun x => w ⬝ᵥ x=b) ≤ c := by
  classical
  obtain ⟨j,hj⟩ : ∃ j,w j≠0 := Function.ne_iff.mp hw
  let f : Unit ↪ Fin h := ⟨fun _ => j,fun _ _ _ => rfl⟩
  let T := Set.range f
  let e : (Unit ⊕ (Tᶜ:Set (Fin h))) ≃ Fin h :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl T)
  have he (u : Unit) : e (.inl u)=j := rfl
  have calc' (x : Unit → ZMod p) (y : (Tᶜ:Set (Fin h)) → ZMod p) :
      w ⬝ᵥ ((Sum.elim x y) ∘ e.symm) = w j*x ()+∑ k,w (e (.inr k))*y k := by
    unfold dotProduct
    rw [←e.sum_comp (fun k => w k*((Sum.elim x y) ∘ e.symm) k)]
    simp [Fintype.sum_sum_type,he]
  refine (iid_pivot_fiber μ e c hc hd _ ?_).trans_eq (by simp)
  intro z u v hu hv
  rw [calc'] at hu hv
  exact funext fun i => mul_left_cancel₀ hj (add_right_cancel (hu.trans hv.symm))

/-- One normal equation on the actual fresh large-alphabet column, with
codimension at least one, costs no more than 1/p+1/H. -/
public theorem wide_pivot {p H h : ℕ} [Fact p.Prime] (hH : 0<H)
    (w : Fin h → ZMod p) (hw : w≠0) (b : ZMod p) :
    (independent (fun _ : Fin h => uniformFin H hH)).prob
      (fun x => w ⬝ᵥ (fun i => ((x i).val:ZMod p))=b) ≤ (p:ℝ)⁻¹+(H:ℝ)⁻¹ := by
  rw [independent_marginal (fun _ : Fin h => uniformFin H hH) (fun _ => residueLaw p H hH)
    (fun _ x => (x.val:ZMod p)) (fun _ _ => rfl) (fun x => w ⬝ᵥ x=b)]
  exact pivot_atom w hw _ _ (by positivity) (fun z => (residue_atom hH z).2) b
end Patience.Primitive.LastRank
