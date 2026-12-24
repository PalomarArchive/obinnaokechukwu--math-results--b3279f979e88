module
public import Patience.PrimitiveLarge
public import Patience.PrimitiveSampleWitness
public import Patience.PrimitiveLastRankTimeline

/-! # Joining five error budgets on one and the same finite probability space -/

namespace Patience.Primitive
open Matrix FiniteLaw Rates

private theorem prob_or {a : Type} [Fintype a] (μ : FiniteLaw a) (A B : a → Prop) :
    μ.prob (fun x => A x ∨ B x) ≤ μ.prob A + μ.prob B := by
  classical
  unfold prob; rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb,μ.nonneg]

/-- Positive simultaneous success from five bounds, with no independence assumption
between the bad events. This intentionally applies to exactly the same sampled matrix. -/
public theorem avoids_five {a : Type} [Fintype a] (μ : FiniteLaw a) (A B C D E : a → Prop)
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (ha : μ.prob A≤a₁) (hb : μ.prob B≤a₂) (hc : μ.prob C≤a₃)
    (hd : μ.prob D≤a₄) (he : μ.prob E≤a₅) (hlt : a₁+a₂+a₃+a₄+a₅<1) :
    ∃ x, ¬A x ∧ ¬B x ∧ ¬C x ∧ ¬D x ∧ ¬E x := by
  classical
  by_contra H
  have hcov (x) : A x ∨ B x ∨ C x ∨ D x ∨ E x := by
    have hx := not_exists.mp H x
    tauto
  have h := prob_congr μ (E:=fun _ => True) (F:=fun x => A x ∨ B x ∨ C x ∨ D x ∨ E x)
    (fun x => iff_true_intro (hcov x) |>.symm)
  rw [prob_true] at h
  have h1 := prob_or μ A (fun x => B x ∨ C x ∨ D x ∨ E x)
  have h2 := prob_or μ B (fun x => C x ∨ D x ∨ E x)
  have h3 := prob_or μ C (fun x => D x ∨ E x)
  have h4 := prob_or μ D E
  linarith

@[expose] public noncomputable def largeCurve (h : ℕ) : ℝ := (h+1:ℕ)*(h^3:ℕ)*(2*((h:ℝ)⁻¹)^6)

open Filter Topology in
public theorem largeCurve_tendsto : Tendsto largeCurve atTop (𝓝 0) := by
  have hz := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
  have H := ((hz.pow 2).add (hz.pow 3)).const_mul (2:ℝ)
  have H' : Tendsto (fun h : ℕ => 2*(((h:ℝ)⁻¹)^2+((h:ℝ)⁻¹)^3)) atTop (𝓝 0) := by simpa using H
  refine H'.congr fun h => ?_
  dsimp [largeCurve]
  by_cases he : h=0
  · simp [he]
  · have hp : (h:ℝ) ≠ 0 := by exact_mod_cast he
    push_cast; field_simp

/-- Deterministic implication from the five complementary events: singularity in a small
prime field either already affects the initial h−64 columns or occurs in the final block;
a large prime is covered by the observed-list event. -/
public theorem rank_from_events {h s t q : ℕ} (hh : 64≤h) (hs : s+t=h-64)
    (S : Fin h → Fin s → Bool) (x : Draw h s t 65)
    (hd : (headMatrix (path q S x) h).det ≠0)
    (hg : ¬badSupport (headMatrix (path q S x) (h/2)) (h/65536))
    (hL : ¬ ((headMatrix (path q S x) h).det ≠ 0 ∧
      ¬badSupport (headMatrix (path q S x) (h/2)) (h/65536) ∧
      ∃ (p : ℕ) (_ : p.Prime), h^6<p ∧ ((headMatrix (path q S x) (h+1)).map (Int.castRingHom (ZMod p))).rank<h))
    (hP : ¬ (¬badSupport (headMatrix (path q S x) (h/2)) (h/65536) ∧
      ∃ p : ℕ, p.Prime ∧ p≤h^6 ∧ ((headMatrix (path q S x) (h-64)).map (Int.castRingHom (ZMod p))).rank<h-64))
    (hW : ¬ ∃ p ∈ LastRank.primesTo (h^6), h-((headMatrix (path q S x) (s+t)).map (Int.castRingHom (ZMod p))).rank=64 ∧
      ((headMatrix (path q S x) (s+t+65)).map (Int.castRingHom (ZMod p))).rank<h) :
    ∀ (p : ℕ) (_ : Fact p.Prime), ((headMatrix (path q S x) (h+1)).map (Int.castRingHom (ZMod p))).rank=h := by
  intro p H
  let P := fun r => (headMatrix (path q S x) r).map (Int.castRingHom (ZMod p))
  have hle : (P (h+1)).rank≤h := by simpa using (P (h+1)).rank_le_card_height
  change (P (h+1)).rank = h
  by_contra! hf
  have hfail : (P (h+1)).rank<h := by omega
  by_cases hp : h^6<p
  · exact hL ⟨hd,hg,p,H.out,hp,hfail⟩
  have hp' : p≤h^6 := by omega
  have hlr : (P (h-64)).rank≤h-64 := by simpa using (P (h-64)).rank_le_card_width
  by_cases hprev : (P (h-64)).rank<h-64
  · exact hP ⟨hg,p,H.out,hp',hprev⟩
  have hfull : (P (h-64)).rank=h-64 := by omega
  apply hW
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨H.out.pos,hp'⟩,H.out⟩,?_,?_⟩
  · change h-(P (s+t)).rank=64; rw [hs,hfull]; omega
  · have e : s+t+65=h+1 := by omega
    rwa [e]

end Patience.Primitive
