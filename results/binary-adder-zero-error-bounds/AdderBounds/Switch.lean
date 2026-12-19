module

public import AdderBounds.FlagBook

@[expose] public section
/-! # Independent repeated books for one switch -/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {A B C Y E V : Type} [DecidableEq A]

abbrev LocalTuple (A B C : Type) := A × Bool × B × C

structure Switch (A B C Y : Type) where
  active : Finset A
  mark : B → Bool
  score : B → ℤ
  out : LocalTuple A B C → Y

namespace Switch
variable (T : Switch A B C Y)

def visible (x : LocalTuple A B C) : Bool × Bool × ℤ :=
  (decide (x.1 ∈ T.active), T.mark x.2.2.1, bitZ x.2.1 + T.score x.2.2.1)

def Valid : Prop :=
  ∀ x y, (x.2.1 = true → x.1 ∈ T.active) → (y.2.1 = true → y.1 ∈ T.active) →
    T.out x = T.out y → T.visible x = T.visible y ∧ (x.2.1 = y.2.1 → x = y)

variable [DecidableEq V] [DecidableEq E] [Fintype E]

def Fixed (d : E → Edge V) (S : Finset (E → B)) : Prop :=
  ∀ x y : ↥S, T.mark ∘ x.val = T.mark ∘ y.val →
    scoreImage d (T.score ∘ x.val) = scoreImage d (T.score ∘ y.val)

abbrev Input (d : E → Edge V) (S : Finset (E → B)) :=
  FlagBook d T.active × ↥S × (E → C)

def atEdge (d : E → Edge V) (S : Finset (E → B)) (x : T.Input d S) (e : E) :
    LocalTuple A B C := (x.1.1 e, flags x.1 e, x.2.1.val e, x.2.2 e)

def repeated (d : E → Edge V) (S : Finset (E → B)) (x : T.Input d S) (e : E) :=
  T.out (T.atEdge d S x e)


omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem certify (see : Y → Bool × Bool × ℤ) (inv : Y → Bool → LocalTuple A B C)
    (h : ∀ x : LocalTuple A B C, (x.2.1 = true → x.1 ∈ T.active) →
      see (T.out x) = T.visible x ∧ inv (T.out x) x.2.1 = x) : T.Valid := by
  intro x y hx hy ho
  constructor
  · exact (h x hx).1.symm.trans ((congrArg see ho).trans (h y hy).1)
  · intro he
    exact (h x hx).2.symm.trans (by rw [ho, he]; exact (h y hy).2)

omit [DecidableEq E] in
private lemma score_add (d : E → Edge V) (x y : E → ℤ) :
    scoreImage d (x+y) = scoreImage d x + scoreImage d y := by
  funext v
  simp [scoreImage, add_mul, sum_add_distrib]

theorem decoded {d : E → Edge V} {S : Finset (E → B)}
    (ht : T.Valid) (hs : T.Fixed d S) : Function.Injective (T.repeated d S) := by
  intro x y h
  have hxy (e : E) := ht (T.atEdge d S x e) (T.atEdge d S y e)
      (flag_active x.1 e) (flag_active y.1 e) (congrFun h e)
  have ha : mask T.active x.1.1 = mask T.active y.1.1 := by
    ext e
    have he := congrArg Prod.fst (hxy e).1
    simp only [mask, mem_filter, mem_univ, true_and]
    exact decide_eq_true_iff.symm.trans ((iff_of_eq (congrArg (fun b => b = true) he)).trans
      decide_eq_true_iff)
  have hm : T.mark ∘ x.2.1.val = T.mark ∘ y.2.1.val :=
    funext fun e => congrArg (fun a => a.2.1) (hxy e).1
  have hsum : bitZ ∘ flags x.1 + T.score ∘ x.2.1.val =
      bitZ ∘ flags y.1 + T.score ∘ y.2.1.val :=
    funext fun e => congrArg (fun a => a.2.2) (hxy e).1
  have he := congrArg (scoreImage d) hsum
  rw [score_add, score_add, hs _ _ hm] at he
  have hf := same_flags ha (add_right_cancel he)
  have hall (e : E) := (hxy e).2 (congrFun hf e)
  exact Prod.ext (flag_ext (funext fun e => congrArg Prod.fst (hall e)) hf)
    (Prod.ext (Subtype.ext (funext fun e => congrArg (fun a => a.2.2.1) (hall e)))
      (funext fun e => congrArg (fun a => a.2.2.2) (hall e)))

end Switch
end AdderBounds.Graph
