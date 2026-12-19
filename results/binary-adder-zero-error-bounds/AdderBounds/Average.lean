module

public import AdderBounds.Profile

@[expose] public section

/-! # Average the genuine score bound over all signs -/

noncomputable section
open Finset Real
namespace AdderBounds.Bin
open AdderBounds.Rank
variable {n l m : ℕ} {G : Group l n} {H : Group m n}

private def localScore (l m : ℕ) (P : Law (Letter l)) (Q : Law (Letter m)) :=
  P.entropy + Q.entropy + (P.prod Q).mean (weight l m) +
    cStar (l+m) * tau P * tau Q

private theorem fixed (ht : 2 ≤ l+m) (hi : Separate G H) (s : Signs l) (r : Signs m) :
    (∑ i, ((G.input s).mean (fun x => ((G.input s).front i x).entropy) +
      (H.input r).mean (fun y => ((H.input r).back i y).entropy) + pairScore G H i s r +
      cStar (l+m) * (G.input s).mean (fun x => tau ((G.input s).front i x)) *
        (H.input r).mean (fun y => tau ((H.input r).back i y)))) ≤ 0 := by
  have e := (G.input s).local_bound (H.input r) join (score (l+m)) (localScore l m)
    (hi s r).2.2 (bin_gain ht)
  rw [partition,logb_one,mul_zero] at e
  simp only [localScore,Law.add,Law.const,Law.smul,Law.mul,Law.current] at e
  exact e

theorem avg_bound (ht : 2 ≤ l+m) (hi : Separate G H) :
    (∑ i, (G.stat Law.front i Law.entropy + H.stat Law.back i Law.entropy - h (l+m) +
      cStar (l+m) * G.stat Law.front i tau * H.stat Law.back i tau)) ≤ 0 := by
  have e := (Law.uniform (Signs l)).le fun s =>
    (Law.uniform (Signs m)).le fun r => fixed ht hi s r
  simp only [Law.mean_sum,Law.add,Law.const,Law.smul,Law.mul,mean_pair] at e
  simp only [sub_eq_add_neg,Group.stat]
  exact e

theorem avg_rate (hi : Separate G H) :
    (∑ i, (G.stat Law.front i Law.entropy + H.stat Law.back i Law.entropy)) =
    G.total + H.total := by
  have e (s : Signs l) (r : Signs m) :
      (∑ i, ((G.input s).mean (fun x => ((G.input s).front i x).entropy) +
      (H.input r).mean (fun y => ((H.input r).back i y).entropy))) = G.total + H.total := by
    rw [Law.chain,sum_entropy _ _ (hi s r).1,sum_entropy _ _ (hi s r).2.1]
  have h := congrArg (fun f : Signs l → Signs m → ℝ =>
    (Law.uniform (Signs l)).mean fun s => (Law.uniform (Signs m)).mean (f s))
    (funext (fun s => funext (e s)))
  simp only [Law.mean_sum,Law.add,Law.const] at h
  exact h
end AdderBounds.Bin
