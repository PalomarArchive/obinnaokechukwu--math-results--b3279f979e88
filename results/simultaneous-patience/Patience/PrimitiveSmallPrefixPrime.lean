module
public import Patience.PrimitiveSmallPrefixCover
/-! # The original product-law bound for a fixed small prime -/
@[expose] public section
namespace Patience.Primitive
open Matrix FiniteLaw Rates Finset
noncomputable section

abbrev ShortStage (h : ℕ) := Fin (sparseCount h) ⊕ Fin (binaryCount h)
def shortStage {h : ℕ} : ShortStage h → Stages h := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
def codim {h : ℕ} (j : Fin (binaryCount h)) : ℕ := h-(sparseCount h+j.val)
def binaryCut (h : ℕ) : ℝ := (2/quarter h)^65
def smallPrimeCost (h p : ℕ) : ℝ :=
  ∑ j : Fin (binaryCount h),((11/10:ℝ)/p)^(codim j)

theorem short_prime_probability {h q p : ℕ} (hr : Room h) (hp : p.Prime)
    (S : Fin h → Fin (sparseCount h) → Bool) (u : ℝ) (hu : 0<u) (hu' : u≤1/2)
    (hk : (2:ℝ)^44*Real.log h≤u*h) :
    (experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65)
      (by have := hr.large; omega : 0<h) u hu.le (by linarith)).prob
      (fun x => ∃ j : ShortStage h, prefixCharge q S p (shortStage j) x) ≤
      (sparseCount h:ℝ)*((h:ℝ)⁻¹)^20+smallPrimeCost h p+(binaryCount h:ℝ)*binaryCut h := by
  classical
  have h0 : 0<h := by have := hr.large; omega
  let μ := experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65) h0 u hu.le (by linarith)
  let cost : ShortStage h → ℝ := Sum.elim (fun _ => ((h:ℝ)⁻¹)^20)
    (fun j => ((11/10:ℝ)/p)^(codim j)+binaryCut h)
  have hh (j : ShortStage h) : μ.prob (prefixCharge q S p (shortStage j))≤cost j := by
    cases j with
    | inl j =>
      exact fixed_charge_at h0 q S u hu.le (by linarith) (.inl j) p (fun M => stageGuard M p)
        _ (by dsimp [cost]; positivity) (fun M hm => sparse_capture hr S u hu hu' hk j M hm)
    | inr j =>
      let d := codim j
      obtain ⟨hd,hT⟩ := binary_dimensions hr j
      have hg : 0≤binaryCut h := by unfold binaryCut quarter; positivity
      have hr0 : 0 ≤ ((11/10:ℝ)/p)^d := by positivity
      refine fixed_charge_at h0 q S u hu.le (by linarith) (.inr (.inl j)) p (fun M => stageGuard M p)
        _ (add_nonneg hr0 hg) ?_
      intro M hm
      have hcap := binary_capture (q:=q) hr S u hu.le (by linarith) j M hm
      by_cases hs : (p:ℝ)≤quarter h
      · exact (hcap.trans (small_binary hr (by omega) hT hp.two_le hs)).trans (le_add_of_nonneg_right hg)
      · exact (hcap.trans (remaining_binary hr hd hT (le_of_not_ge hs))).trans (le_add_of_nonneg_left hr0)
  have hc := union_bound μ (univ : Finset (ShortStage h)) (fun j => prefixCharge q S p (shortStage j))
    _ (fun x (H : ∃ j : ShortStage h,prefixCharge q S p (shortStage j) x) =>
      let ⟨j,hj⟩ := H; ⟨j,mem_univ _,hj⟩)
  refine (hc.trans (sum_le_sum (fun j _ => hh j))).trans_eq ?_
  rw [Fintype.sum_sum_type]
  simp [cost,smallPrimeCost,sum_add_distrib,add_assoc]

end
end Patience.Primitive
end
