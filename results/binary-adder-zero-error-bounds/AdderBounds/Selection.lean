module

public import AdderBounds.Chain

@[expose] public section

/-! # Lift local coupling bounds to opposite histories -/

noncomputable section
open Finset Real Function
namespace AdderBounds.Law
variable {n : ℕ} {A B J : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable (P : Law (Word n A)) (Q : Law (Word n B))
def support := {z : Word n A × Word n B | P.p z.1 ≠ 0 ∧ Q.p z.2 ≠ 0}
variable {C : Type} [Fintype C] [Nonempty C]
theorem local_bound (f : A → B → C) (w : C → ℝ) (F : Law A → Law B → ℝ)
    (hi : Set.InjOn (letterMap f) (P.support Q))
    (hl : ∀ U V, ∃ T : Plan U V, F U V ≤ T.reward (fun x => w (f x.1 x.2))) :
    (∑ i, P.mean fun x => Q.mean fun y => F (P.front i x) (Q.back i y)) ≤
      n * logb 2 (∑ s, (2:ℝ)^w s) := by
  choose T hT using hl
  let K (U : Law A) (V : Law B) (a : A) (b : B) := (T U V).law.p (a,b)
  let D := P.both Q
  let c : Coupling D := {
    g i x y := K (P.front i x) (Q.back i y)
    nonneg i x y a b := (T _ _).law.nonneg (a,b)
    row i x y a := (T (P.front i x) (Q.back i y)).row a
    col i x y b := (T (P.front i x) (Q.back i y)).col b
    past i x y j a h := by
      have e : P.front i (update x j a) = P.front i x :=
        Law.ext (congrFun (D.past i x j a h))
      rw [e]
    future i x y j b h := by
      have e : Q.back i (update y j b) = Q.back i y :=
        Law.ext (congrFun (D.future i y j b h))
      rw [e] }
  have hs : Supports D = P.support Q := by
    unfold Supports D
    rw [both_x,both_y]
    rfl
  have hc := c.score f w (hs.symm ▸ hi)
  calc
    _ ≤ ∑ i, P.mean fun x => Q.mean fun y =>
        (T (P.front i x) (Q.back i y)).reward (fun z => w (f z.1 z.2)) :=
      sum_le_sum fun i _ => P.le fun x => Q.le fun y => hT _ _
    _ ≤ _ := by
      simpa only [mean,Plan.reward_sum,mul_sum,mul_assoc,D,both_x,both_y,c,K] using hc

end AdderBounds.Law
