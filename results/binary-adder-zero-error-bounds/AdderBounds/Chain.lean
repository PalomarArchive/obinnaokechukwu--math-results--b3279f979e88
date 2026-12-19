module

public import AdderBounds.Realization
public import AdderBounds.Affine

@[expose] public section

/-! # Conditional resampling and entropy of genuine word laws -/

noncomputable section
open Finset Real Function
namespace AdderBounds.Law
variable {n : ℕ} {A B J : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
def flat (J A : Type) [LinearOrder J] [Fintype A] [Nonempty A] : WordLaw.Fallback J A :=
  ⟨fun _ _ => (uniform A).p,fun _ _ => (uniform A).nonneg,fun _ _ => (uniform A).total,
   fun _ _ _ _ _ => rfl⟩
variable (P : Law (Word n A)) (Q : Law (Word n B))
def forward : WordLaw (Fin n) A := ⟨P.p,P.nonneg,P.total⟩
def reverse : WordLaw (Fin n)ᵒᵈ A := ⟨P.p,P.nonneg,P.total⟩
def front (i : Fin n) (x : Word n A) : Law A :=
  ⟨P.forward.cond (flat _ _) i x,P.forward.cond_nonneg (flat _ _) i x,
   P.forward.cond_sum (flat _ _) i x⟩
def back (i : Fin n) (x : Word n A) : Law A :=
  ⟨P.reverse.cond (flat _ _) i x,P.reverse.cond_nonneg (flat _ _) i x,
   P.reverse.cond_sum (flat _ _) i x⟩
def both := oppositeSources P.forward Q.reverse (flat _ _) (flat _ _)
theorem both_x : (P.both Q).xMass = P.p :=
  (realizes P.forward Q.reverse (flat _ _) (flat _ _)).1
theorem both_y : (P.both Q).yMass = Q.p :=
  (realizes P.forward Q.reverse (flat _ _) (flat _ _)).2

private theorem kernel (i : Fin n) (x : Word n A) (y : Word n B) (a : A) (b : B) :
    (Coupling.independent (P.both Q)).g i x y a b =
    ((P.front i x).prod (Q.back i y)).p (a,b) := rfl

theorem current (i : Fin n) (f : A × B → ℝ) :
    P.mean (fun x => Q.mean fun y => ((P.front i x).prod (Q.back i y)).mean f) =
    P.mean (fun x => Q.mean fun y => f (x i,y i)) := by
  have hh : Coupling.AtCut (n:=n) (α:=A) (β:=B) i (fun x y => f (x i,y i)) := by
    constructor
    · intro x y j a h; simp [update_of_ne h.ne]
    · intro x y j b h; simp [update_of_ne h.ne']
  have h := (Coupling.independent (P.both Q)).cut_law i _ hh
  simp only [Coupling.independent_joint,Coupling.meanAt,update_self,both_x,both_y,kernel] at h
  simpa only [mean,Fintype.sum_prod_type,mul_sum,mul_assoc] using h.symm

theorem front_mean (i : Fin n) (f : A → ℝ) :
    P.mean (fun x => (P.front i x).mean f) = P.mean (fun x => f (x i)) := by
  simpa only [prod_mean,const] using P.current P i (fun z => f z.1)

theorem back_mean (i : Fin n) (f : A → ℝ) :
    P.mean (fun x => (P.back i x).mean f) = P.mean (fun x => f (x i)) := by
  simpa only [prod_mean,const] using P.current P i (fun z => f z.2)

theorem chain : (∑ i, (P.mean (fun x => (P.front i x).entropy) +
    Q.mean (fun y => (Q.back i y).entropy))) = P.entropy + Q.entropy := by
  have h := (Coupling.independent (P.both Q)).entropy_identity
  simp only [Coupling.independent_joint,both_x,both_y,kernel] at h
  let G (i : Fin n) (x : Word n A) (y : Word n B) := (P.front i x).prod (Q.back i y)
  calc
    _ = ∑ i, P.mean (fun x => Q.mean fun y => (G i x y).entropy) := by
      simp only [G,entropy_prod,add,const]
    _ = (P.prod Q).entropy := by
      simpa only [G,entropy,mean,Fintype.sum_prod_type,mul_sum,mul_assoc,prod] using h.symm
    _ = _ := P.entropy_prod Q

end AdderBounds.Law
