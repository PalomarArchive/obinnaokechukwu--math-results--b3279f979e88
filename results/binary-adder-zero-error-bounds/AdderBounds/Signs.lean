module

public import AdderBounds.Selection
public import AdderBounds.Capacity

@[expose] public section

/-! # Complement whole words; compute average one-letter law -/

noncomputable section
open Finset Real Function
namespace AdderBounds.Bin
variable {n l m j : ℕ}
structure Group (j n : ℕ) where
  books : Books j n
  inhabited : ∀ k, (books k).Nonempty
def flip (s a : Fin 2) : Fin 2 := if s=0 then a else 1-a
namespace Group
variable (G : Group j n)
instance msg : Nonempty (Message G.books) :=
  ⟨fun i => ⟨(G.inhabited i).choose,(G.inhabited i).choose_spec⟩⟩
def read (s : Signs j) (x : Message G.books) : Word n (Letter j) :=
  fun i => count (fun k => flip (s k) ((x k).val i))
def input (s : Signs j) := (Law.uniform (Message G.books)).push (G.read s)
def total := ∑ k, logb 2 (G.books k).card
end Group

private def exchange (G : Group j n) (s : Signs j) (x y : Message G.books) :
    Message G.books := fun i => if s i=0 then x i else y i

private theorem swaps :
    ∀ s a b : Fin 2, (flip s a).val + (if s=0 then b else a).val =
      (flip s b).val + (if s=0 then a else b).val := by decide

theorem signed (G : Group j n) (hi : Injective (output G.books)) (s : Signs j) :
    Injective (G.read s) := by
  intro x y e
  have h : exchange G s x y = exchange G s y x := by
    apply hi
    funext i
    have h₀ : (G.read s x i).val + output G.books (exchange G s y x) i =
        (G.read s y i).val + output G.books (exchange G s x y) i := by
      unfold Group.read count output
      dsimp only
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : s k = 0 <;>
        simpa only [exchange,h,↓reduceIte] using swaps (s k) ((x k).val i) ((y k).val i)
    rw [e] at h₀
    exact (Nat.add_left_cancel h₀).symm
  funext k
  have h' := congrFun h k
  unfold exchange at h'
  by_cases hs : s k=0
  · simpa [hs] using h'
  · simpa [hs] using h'.symm

theorem sum_entropy (G : Group j n) (s : Signs j) (hi : Injective (G.read s)) :
    (G.input s).entropy = G.total := by
  rw [Group.input,Law.inj_entropy _ hi,Law.entropy_uniform,message_card,Nat.cast_prod,
    Real.logb_prod]
  · rfl
  · intro k _
    exact ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (G.inhabited k)))

private def toggles (x : Signs j) : Signs j ≃ Signs j where
  toFun s i := flip (s i) (x i)
  invFun s i := flip (s i) (x i)
  left_inv s := funext fun i =>
    (show ∀ s a, flip (flip s a) a = s by decide) (s i) (x i)
  right_inv s := funext fun i =>
    (show ∀ s a, flip (flip s a) a = s by decide) (s i) (x i)

theorem averaged (G : Group j n) (i : Fin n) (f : Letter j → ℝ) :
    (Law.uniform (Signs j)).mean (fun s => (G.input s).mean fun x => f (x i)) =
    (law j).mean f := by
  unfold Group.input law
  simp_rw [Law.push_mean]
  rw [Law.commute]
  have e (x : Message G.books) :
      (Law.uniform (Signs j)).mean (fun s => f (G.read s x i)) =
      (Law.uniform (Signs j)).mean (fun s => f (count s)) :=
    Law.uniform_equiv (toggles (fun k => (x k).val i)) (fun s => f (count s))
  simp_rw [e,Law.const]
end AdderBounds.Bin
