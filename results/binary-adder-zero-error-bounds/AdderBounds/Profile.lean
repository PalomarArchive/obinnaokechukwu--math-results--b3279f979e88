module

public import AdderBounds.Split

@[expose] public section

/-! # Conditional entropy profiles and independent mean score -/

noncomputable section
open Finset Real Function
namespace AdderBounds.Bin
open AdderBounds.Rank
variable {n l m j t : ℕ}
abbrev Kernel (n j : ℕ) :=
  Law (Word n (Letter j)) → Fin n → Word n (Letter j) → Law (Letter j)
def Group.stat (G : Group j n) (K : Kernel n j) (i : Fin n) (F : Law (Letter j) → ℝ) :=
  (Law.uniform (Signs j)).mean fun s => (G.input s).mean fun x => F (K (G.input s) i x)
def Profile (t j : ℕ) (a p : ℝ) :=
  0 ≤ p ∧ a ≤ h j ∧ a ≤ delta t + u t j * p
def pairScore (G : Group l n) (H : Group m n) (i : Fin n) (s : Signs l) (r : Signs m) :=
  (G.input s).mean fun x => (H.input r).mean fun y => weight l m (x i,y i)

private theorem cross (P : Law (Letter j)) : P.entropy ≤ -P.mean (score j) := by
  have h := cross_entropy P.p (law j).p id P.nonneg pos P.total (law j).total
    Function.injective_id.injOn
  change P.mean (fun a => -logb 2 (P.p a) + logb 2 ((law j).p a)) ≤ 0 at h
  have he : P.mean (score j) = P.mean (fun a => logb 2 ((law j).p a)) :=
    P.congr fun _ _ => score_eq _
  rw [Law.add,← Law.entropy,← he] at h
  linarith

theorem profile (ht : 2 ≤ t) (hj : 0 < j) (G : Group j n) (K : Kernel n j) (i : Fin n)
    (hk : ∀ (P : Law (Word n (Letter j))) (f : Letter j → ℝ),
      P.mean (fun x => (K P i x).mean f) = P.mean (fun x => f (x i))) :
    Profile t j (G.stat K i Law.entropy) (G.stat K i tau) := by
  let S := Law.uniform (Signs j)
  refine ⟨?_,?_,?_⟩
  · have e := S.le fun s => (G.input s).le fun x => tau_nonneg (K (G.input s) i x)
    simp only [Law.const] at e
    exact e
  · have e := S.le fun s => (G.input s).le fun x => cross (K (G.input s) i x)
    simp only [Law.neg,hk,S,averaged,mean_score,neg_neg] at e
    exact e
  · have e := S.le fun s => (G.input s).le fun x => tie ht hj (K (G.input s) i x)
    simp only [Law.add,Law.const,Law.smul] at e
    exact e

theorem mean_pair (G : Group l n) (H : Group m n) (i : Fin n) :
    (Law.uniform (Signs l)).mean (fun s => (Law.uniform (Signs m)).mean (pairScore G H i s)) =
    -h (l+m) := by
  have e (s : Signs l) : (Law.uniform (Signs m)).mean (pairScore G H i s) =
      (G.input s).mean fun x => (law m).mean fun b => score (l+m) (join (x i) b) := by
    unfold pairScore
    rw [Law.commute]
    apply Law.congr
    intro x _
    exact averaged H i (fun b => score (l+m) (join (x i) b))
  simp_rw [e]
  exact (averaged G i (fun a => (law m).mean fun b => score (l+m) (join a b))).trans
    ((convolution_mean l m (score (l+m))).trans (mean_score _))

end AdderBounds.Bin
