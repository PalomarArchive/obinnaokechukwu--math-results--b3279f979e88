module
public import Patience.PrimitiveLastRankResidue
import Mathlib.Algebra.Order.Ring.Pow
/-! # Complete-period comparison for the entire final block
A lower bound on the common part of the laws controls every event, without
conditioning on which entries succeeded or assuming any future result. -/
open Finset
open scoped BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw

@[expose] public noncomputable def fieldLaw (p : ℕ) [NeZero p] : FiniteLaw (ZMod p) where
  weight _ := (p:ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [ZMod.card,NeZero.ne p]

public theorem dom_tensor {a i : Type} [Fintype a] [Fintype i] [DecidableEq i]
    (μ ν : FiniteLaw a) (c : ℝ) (hc : 0≤c) (hd : ∀ x,c*ν.weight x≤μ.weight x) (z : i → a) :
    c^(Fintype.card i)*(independent (fun _ : i => ν)).weight z ≤
      (independent (fun _ : i => μ)).weight z := by
  rw [independent_weight,independent_weight]
  have H := prod_le_prod₀ (s:=univ) (fun j (_ : j ∈ (univ : Finset i)) =>
    mul_nonneg hc (ν.nonneg (z j))) (fun j _ => hd (z j))
  simpa [prod_mul_distrib] using H

public theorem dom_event {a : Type} [Fintype a] (μ ν : FiniteLaw a) (c : ℝ)
    (h1 : c≤1) (hd : ∀ x,c*ν.weight x≤μ.weight x) (E : a → Prop) :
    μ.prob E ≤ ν.prob E+(1-c) := by
  classical
  have both (m : FiniteLaw a) : m.prob E+m.prob (fun x => ¬E x)=1 := by
    simpa only [←m.total] using (show m.prob E+m.prob (fun x => ¬E x)=∑ x,m.weight x by
      unfold prob; rw [←sum_add_distrib]
      exact sum_congr rfl fun i _ => by by_cases he : E i <;> simp [he])
  have hh : c*ν.prob (fun x => ¬E x)≤μ.prob (fun x => ¬E x) := by
    unfold prob; rw [mul_sum]
    exact sum_le_sum fun i _ => by by_cases he : E i <;> simp [he,hd]
  have hnn : 0≤ν.prob E := sum_nonneg (fun i _ => by change 0 ≤ (if E i then ν.weight i else 0); split <;> simp [ν.nonneg])
  nlinarith only [both μ,both ν,hh,mul_nonneg hnn (sub_nonneg.mpr h1),
    congrArg (c*·) (both ν)]

/-- Cast all h(L+1) original integer draws to residues. The total
comparison error h(L+1)p/H is valid for every event on those residues. -/
public theorem block_coupling {h f p H : ℕ} [NeZero p] (hH : 0<H) (hpH : p≤H)
    (E : (Fin f → Fin h → ZMod p) → Prop) :
    (independent (fun _ : Fin f => independent (fun _ : Fin h => uniformFin H hH))).prob
      (fun x => E (fun j i => ((x j i).val : ZMod p))) ≤
      (independent (fun _ : Fin f => independent (fun _ : Fin h => fieldLaw p))).prob E+
        (h:ℝ)*f*p/H := by
  let μ := uniformFin H hH
  let ν := residueLaw p H hH
  let r (z : Fin H) := (z.val:ZMod p)
  have he (F : (Fin h → ZMod p) → Prop) : (independent (fun _ : Fin h => μ)).prob
      (fun x => F (fun i => r (x i))) = (independent (fun _ : Fin h => ν)).prob F :=
    independent_marginal _ _ (fun _ => r) (fun _ _ => rfl) F
  have full := independent_marginal (fun _ : Fin f => independent (fun _ : Fin h => μ))
    (fun _ : Fin f => independent (fun _ : Fin h => ν)) (fun _ x i => r (x i))
    (fun _ z => (he (fun y => y=z)).trans (prob_single _ z)) E
  rw [show _ = _ from full]
  let c := 1-(p:ℝ)/H
  have hH0 : 0<(H:ℝ) := by exact_mod_cast hH
  have hp0 : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have hr : (p:ℝ)/H ≤ 1 := (div_le_one hH0).mpr (by exact_mod_cast hpH)
  have hc0 : 0≤c := sub_nonneg.mpr hr
  have hc1 : c≤1 := by dsimp [c]; linarith [div_nonneg hp0.le hH0.le]
  have hc (x : Fin h → ZMod p) : c^h*(independent (fun _ : Fin h => fieldLaw p)).weight x ≤
      (independent (fun _ : Fin h => ν)).weight x := by
    simpa using dom_tensor ν (fieldLaw p) c hc0 (fun z => (residue_atom hH z).1) x
  apply (dom_event _ _ ((c^h)^f)
    (pow_le_one₀ (pow_nonneg hc0 _) (pow_le_one₀ hc0 hc1))
    (fun x => by simpa using dom_tensor _ _ (c^h) (pow_nonneg hc0 _) hc x) E).trans
  apply add_le_add_right
  have Hbern := one_add_mul_le_pow (a := -((p:ℝ)/H)) (by linarith : -2≤-((p:ℝ)/H)) (h*f)
  rw [←pow_mul]; change 1-(1-(p:ℝ)/H)^(h*f)≤_
  push_cast at Hbern
  simp only [←sub_eq_add_neg] at Hbern
  linarith only [Hbern,show (h:ℝ)*f*(-((p:ℝ)/H))= -(h*f*p/H) by ring]
end Patience.Primitive.LastRank
