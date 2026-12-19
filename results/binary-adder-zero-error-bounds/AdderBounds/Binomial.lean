module

public import AdderBounds.Finite

@[expose] public section

/-! # Sign sums, exact masses, convolution and entropy comparisons -/

noncomputable section
open Finset Real
namespace AdderBounds.Bin
abbrev Signs (j : ℕ) := Fin j → Fin 2
abbrev Letter (j : ℕ) := Fin (j+1)
variable {l m j : ℕ}
def count (x : Signs j) : Letter j :=
  ⟨∑ i, (x i).val, Nat.lt_succ_of_le (calc
    _ ≤ ∑ _i : Fin j, 1 := sum_le_sum fun i _ => by omega
    _ = j := by simp)⟩
def law (j : ℕ) := (Law.uniform (Signs j)).push count
def join (a : Letter l) (b : Letter m) : Letter (l+m) :=
  ⟨a.val+b.val, by omega⟩
def score (j : ℕ) (x : Letter j) := Rank.wt j x.val

private def subset (x : Signs j) : Finset (Fin j) := univ.filter (fun i => x i=1)
private def bits (s : Finset (Fin j)) : Signs j := fun i => if i ∈ s then 1 else 0

private theorem weight (x : Signs j) : (count x).val = (subset x).card := by
  classical
  have e (i : Fin j) : (x i).val = if x i=1 then 1 else 0 := by
    split <;> omega
  simp [count,e,sum_boole,subset]

private theorem bits_inv (s : Finset (Fin j)) : subset (bits s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [subset,bits,h]

private def fibre (k : Letter j) :
    {x : Signs j // count x = k} ≃ {s : Finset (Fin j) // s.card = k.val} where
  toFun x := ⟨subset x.val, by rw [← weight,x.property]⟩
  invFun s := ⟨bits s.val,Fin.ext (by rw [weight,bits_inv,s.property])⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change bits (subset x.val) i = x.val i
    by_cases h : x.val i=1
    · simp [bits,subset,h]
    · have hx : x.val i = 0 := by omega
      simp [bits,subset,hx]
  right_inv s := Subtype.ext (bits_inv s.val)

theorem mass (x : Letter j) : (law j).p x = binMass j x.val := by
  have hc := Fintype.card_congr (fibre x)
  rw [Fintype.card_subtype,Fintype.card_finset_len,Fintype.card_fin] at hc
  have hm : (law j).p x = (law j).mean (fun s => if s = x then 1 else 0) := by
    simp [Law.mean]
  rw [hm,law,Law.push_mean]
  simp only [Law.mean, Law.uniform, ← mul_sum, sum_boole, hc]
  simp [binMass,Signs,div_eq_mul_inv,mul_comm]

theorem pos (x : Letter j) : 0 < (law j).p x := by
  have := Nat.choose_pos (show x.val ≤ j by omega)
  rw [mass,binMass]
  positivity

private theorem append (x : Signs l × Signs m) :
    count (Fin.appendEquiv l m x) = join (count x.1) (count x.2) := by
  apply Fin.ext
  change ∑ i, (Fin.append x.1 x.2 i).val = _ + _
  rw [Fin.sum_univ_add]
  simp [Fin.append,count,Fin.addCases_left,Fin.addCases_right]

theorem convolution_mean (l m : ℕ) (f : Letter (l+m) → ℝ) :
    (law l).mean (fun a => (law m).mean (fun b => f (join a b))) =
      (law (l+m)).mean f := by
  unfold law
  simp_rw [Law.push_mean]
  rw [← Law.uniform_equiv (Fin.appendEquiv l m),← Law.uniform_prod,Law.prod_mean]
  simp_rw [append]

theorem convolution (l m : ℕ) :
    ((law l).prod (law m)).push (fun x => join x.1 x.2) = law (l+m) := by
  apply Law.ext
  intro x
  let f (a : Letter (l+m)) := if a=x then (1:ℝ) else 0
  have hp (P : Law (Letter (l+m))) : P.p x = P.mean f := by simp [Law.mean,f]
  rw [hp,hp (law _),Law.push_mean,Law.prod_mean]
  exact convolution_mean _ _ _

theorem score_eq (x : Letter j) : score j x = logb 2 ((law j).p x) := by
  rw [mass]; rfl

theorem partition (j : ℕ) : ∑ x, (2:ℝ) ^ (score j x) = 1 := by
  simp_rw [score_eq,Real.rpow_logb (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≠ 1)
    (pos _)]
  exact (law _).total

theorem entropy (j : ℕ) : (law j).entropy = h j := by
  rw [h,← Fin.sum_univ_eq_sum_range]
  simp only [Law.entropy,Law.mean,mass,mul_neg,neg_mul]

theorem mean_score (j : ℕ) : (law j).mean (score j) = -h j := by
  rw [← entropy,Law.entropy,Law.neg,neg_neg]
  exact (law _).congr fun a _ => score_eq _

theorem strict_h : StrictMono h := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [← entropy,← entropy (j+1),show (law (j+1)).entropy = (law (j+1)).mean (fun x => -logb 2 ((law (j+1)).p x)) from rfl,← convolution_mean j 1]
  let g (a : Letter j) (b : Letter 1) := -logb 2 ((law (j+1)).p (join a b))
  rw [(law j).commute (law 1) g]
  rw [← (law 1).const (law j).entropy]
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro b _
  apply mul_lt_mul_of_pos_left _ (pos b)
  change (law j).entropy < (law j).mean (fun a => -logb 2 ((law (j+1)).p (join a b)))
  refine (law j).strict_cross (law (j+1)) (f:=fun a => join a b) ?_ ?_ pos pos
  · intro a a' he
    apply Fin.ext
    have h : a.val + b.val = a'.val + b.val := congrArg Fin.val he
    omega
  · intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp [Letter] at this

theorem subadd (l m : ℕ) : h (l+m) ≤ h l + h m := by
  have e := ((law l).prod (law m)).push_entropy (fun x => join x.1 x.2)
  rwa [convolution,Law.entropy_prod,entropy,entropy,entropy] at e

theorem h_bound (j : ℕ) : h j ≤ logb 2 ((j:ℝ)+1) := by
  let Q := Law.uniform (Letter j)
  have e := cross_entropy (law j).p Q.p id (law j).nonneg
    (by intro x; simp [Q,Law.uniform,Letter]; positivity) (law j).total Q.total
    Function.injective_id.injOn
  change (law j).mean (fun x => -logb 2 ((law j).p x) + logb 2 (1/(Fintype.card (Letter j):ℝ))) ≤ 0 at e
  rw [Law.add, Law.const,←Law.entropy,entropy] at e
  simp only [Letter,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at e
  rw [logb_div one_ne_zero (by positivity),logb_one] at e
  linarith

end AdderBounds.Bin
