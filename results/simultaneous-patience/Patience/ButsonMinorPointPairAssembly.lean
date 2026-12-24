module
public import Patience.ButsonMinorPointPairAP
public import Patience.ButsonMinorPointDyadic

/-! # Harper §3 actual shell phase and arithmetic pair envelopes

We combine the published exact height, true shell right set and
the two residue treatments. The remaining inputs are upper bounds on
the actual arithmetic progressions, not abstract character sums. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The nonzero-residue maximum of actual progression counts after
fixing one member of the pair. -/
def minorAPResidueEnvelope (S : Finset ℕ) (X r : ℕ) [NeZero r] (y : ℝ) : ℕ :=
  (Finset.univ.erase (0:ZMod r)).sup (fun b : ZMod r =>
    ∑ m ∈ S, (minorSmoothProgression X y 0 X ((m:ZMod r)+b).val r).card)

/-- The actual close-progression counts after fixing one member. -/
def minorAPCloseEnvelope (S : Finset ℕ) (X r : ℕ) (y U : ℝ) : ℕ :=
  ∑ m ∈ S, (minorSmoothProgression X y ((m:ℝ)-U) (2*U) (m%r) r).card

/-- With the exact Harper threshold and actual shell right set,
the true paired geometric cap is bounded by actual arithmetic
progressions. The positive-distance split is only used when δ≠0. -/
theorem minorHarper_shell_pair_le_ap (X j n J : ℕ) {a q p : ℕ} {y δ V : ℝ}
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (hy : 0<y) (hpy : (p:ℝ)≤y)
    (hδ : δ≠0) (hV : 0<V)
    (hJ : (X:ℝ)/((2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y)≤(2:ℝ)^J*V) :
    let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
    let S := minorShellRight X y U p
    let r := minorPhaseDen q p
    letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
    (∑ n₁ ∈ S, ∑ n₂ ∈ S,
      minorGeometricCap n (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*((a:ℝ)/(q:ℝ)+δ))) ≤
        (minorAPResidueEnvelope S X r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
          ((n:ℝ)*(minorAPCloseEnvelope S X r y V:ℝ) +
            ∑ k ∈ range J, (minorAPCloseEnvelope S X r y ((2:ℝ)^(k+1)*V):ℝ)/
              ((2:ℝ)^k*V*|(p:ℝ)*δ|)) := by
  classical
  dsimp only
  let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
  let S := minorShellRight X y U p
  let r := minorPhaseDen q p
  let _ : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  have hS : S⊆friables X y := fun m hm => (Finset.mem_filter.mp hm).1
  have hn (m : ℕ) (hm : m∈S) : (m:ℝ)≤(X:ℝ)/U := (Finset.mem_filter.mp hm).2.1
  have hphase (n₁ : ℕ) (hn₁ : n₁∈S) (n₂ : ℕ) (hn₂ : n₂∈S) :
      |((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ|≤1/(2*(q:ℝ)) :=
    minorDyadicPhase_error (j:=j) (by positivity) hy hq hpy (hn n₁ hn₁) (hn n₂ hn₂)
  have hpair (b : ZMod r) (hb : b≠0) :
      (minorResiduePairCount S r b:ℝ)≤(minorAPResidueEnvelope S X r y:ℝ) := by
    exact_mod_cast (minorResiduePairCount_le_AP S X r y b hS).trans
      (Finset.le_sup (s := Finset.univ.erase (0:ZMod r)) (f := fun b : ZMod r =>
        ∑ m ∈ S, (minorSmoothProgression X y 0 X ((m:ZMod r)+b).val r).card)
        (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b⟩))
  have hcover (n₁ : ℕ) (hn₁ : n₁∈S) (n₂ : ℕ) (hn₂ : n₂∈S) :
      |(n₁:ℝ)-(n₂:ℝ)|≤(2:ℝ)^J*V := by
    have ha₁ : (0:ℝ)≤n₁ := by positivity
    have ha₂ : (0:ℝ)≤n₂ := by positivity
    have hh : |(n₁:ℝ)-(n₂:ℝ)|≤(X:ℝ)/U := by
      rw [abs_le]
      constructor <;> linarith only [hn n₁ hn₁,hn n₂ hn₂,ha₁,ha₂]
    exact hh.trans hJ
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have hδ' : (p:ℝ)*δ≠0 := mul_ne_zero hp0 hδ
  have hmain := minorGeometricPair_split (n:=n) S hq hp ha
    (show (0:ℝ)≤(minorAPResidueEnvelope S X r y:ℝ) by positivity) hphase hpair
  apply hmain.trans
  apply add_le_add_right
  have hz := minorCloseResiduePair_weighted_le S r n J hV hδ' hcover
  simp only [← mul_assoc] at hz
  refine hz.trans ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (minorCloseResiduePairCount S r V:ℝ) ≤ (minorAPCloseEnvelope S X r y V:ℝ)
    unfold minorAPCloseEnvelope
    exact_mod_cast minorCloseResiduePairCount_le_AP S X r y V hS
  · apply Finset.sum_le_sum
    intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    let W := (2:ℝ)^(k+1)*V
    change (minorCloseResiduePairCount S r W:ℝ) ≤ (minorAPCloseEnvelope S X r y W:ℝ)
    unfold minorAPCloseEnvelope
    exact_mod_cast minorCloseResiduePairCount_le_AP S X r y W hS

end
end Patience.Sharp
