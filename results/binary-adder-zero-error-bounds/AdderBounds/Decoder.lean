module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section

/-! # Decoding from the sum of a hidden flag and an integer score
The alphabet X is the simultaneous product, not a single-switch restriction.
-/
namespace AdderBounds
variable {X Y A B I E G : Type}

/-- Three requirements on the enlarged product in §5. -/
structure Short (X Y A B I : Type) where
  out : X → Y
  activity : X → A
  mask : X → B
  flag : X → I → ℤ
  score : X → I → ℤ
  masks : ∀ x y, out x = out y → activity x = activity y ∧ mask x = mask y
  sumKnown : ∀ x y, out x = out y → flag x + score x = flag y + score y
  decode : ∀ x y, out x = out y → flag x = flag y → x = y

namespace Short
variable (S : Short X Y A B I)
def repeated (x : E → X) : E → Y := S.out ∘ x
def flags (x : E → X) (i : I) : E → ℤ := fun e => S.flag (x e) i
def scores (x : E → X) (i : I) : E → ℤ := fun e => S.score (x e) i
private lemma known (x y : E → X) (h : S.repeated x = S.repeated y) :
    S.activity ∘ x = S.activity ∘ y ∧ S.mask ∘ x = S.mask ∘ y ∧
      ∀ i, S.flags x i + S.scores x i = S.flags y i + S.scores y i := by
  have out (e : E) : S.out (x e) = S.out (y e) := congrFun h e
  exact ⟨funext fun e => (S.masks _ _ (out e)).1,
    funext fun e => (S.masks _ _ (out e)).2,
    fun i => funext fun e => congrFun (S.sumKnown _ _ (out e)) i⟩

private lemma finish (x y : E → X) (h : S.repeated x = S.repeated y)
    (hf : ∀ i, S.flags x i = S.flags y i) : x = y := by
  funext e
  apply S.decode _ _ (congrFun h e)
  exact funext fun i => congrFun (hf i) e

/-- Lemma 8. Each switch has its own additive matrix action. Multiple
simultaneous switches and any number of rows and columns are allowed. -/
theorem image_fibre [AddCommGroup G] (D : I → ((E → ℤ) →+ G))
    (rep : (E → A) → I → G → E → ℤ) (fib : (E → B) → I → G)
    (U : Set (E → X))
    (hr : ∀ x ∈ U, ∀ i, rep (S.activity ∘ x) i (D i (S.flags x i)) = S.flags x i)
    (hs : ∀ x ∈ U, ∀ i, D i (S.scores x i) = fib (S.mask ∘ x) i) :
    Set.InjOn S.repeated U := by
  intro x hx y hy h
  obtain ⟨ha, hm, he⟩ := S.known x y h
  apply S.finish _ _ h
  intro i
  have q := congrArg (D i) (he i)
  rw [map_add, map_add, hs x hx i, hs y hy i, hm] at q
  have df := add_right_cancel q
  exact (hr x hx i).symm.trans (by rw [ha, df, hr _ hy])

end Short
namespace Short

/-- §8.2 replaces the fixed fibre by a gap of 44 between total flag values. -/
theorem interval_44 (S : Short X Y A B Unit) [Fintype E]
    (U : Set (E → X)) (k : (E → X) → ℤ)
    (pick : (E → A) → ℤ → E → ℤ)
    (hf : ∀ x ∈ U, ∑ e, S.flags x () e = 44 * k x)
    (hr : ∀ x ∈ U, S.flags x () = pick (S.activity ∘ x) (k x))
    (hs : ∀ x ∈ U, 130 ≤ ∑ e, S.scores x () e ∧ (∑ e, S.scores x () e) ≤ 173) :
    Set.InjOn S.repeated U := by
  intro x hx y hy h
  obtain ⟨ha, _, he⟩ := S.known x y h
  have q := congrArg (fun z : E → ℤ => ∑ e, z e) (he ())
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf x hx, hf y hy] at q
  have h1 := hs x hx
  have h2 := hs y hy
  have hk : k x = k y := by omega
  apply S.finish _ _ h
  rintro ⟨⟩
  rw [hr _ hx, hr _ hy, ha, hk]

end Short
end AdderBounds
