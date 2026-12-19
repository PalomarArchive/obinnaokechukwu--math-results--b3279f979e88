module

public import AdderBounds.RateTransfer

@[expose] public section

/-! # Independent senders of binary block words
A Cartesian encoder allows the j-th sender of any tuple to be
replaced by that sender of an independently chosen tuple, for every
sender at once. This is an exact surjectivity check, not a rate proxy.
-/
noncomputable section
namespace AdderBounds.Graph.Config
open Finset
variable {X Y E : Type} {w t : ℕ}
def Emits (t : ℕ) (out : X → E → Word w ℕ) : Prop :=
  ∃ send : Fin t → X → E → Word w (Fin 2),
    (∀ x e i, out x e i = ∑ j, (send j x e i).val) ∧
    (∀ v : Fin t → X, ∃ x, ∀ j, send j x = send j (v j))
theorem Emits.cons {out : X → E → Word w ℕ} (h : Emits t out)
    (f : Y → E → Word w (Fin 2)) :
    Emits (t+1) (fun x : Y × X => fun e i => (f x.1 e i).val + out x.2 e i) := by
  obtain ⟨g,hg,hi⟩ := h
  let a : Fin (t+1) → Y × X → E → Word w (Fin 2) :=
    Fin.cons (fun x => f x.1) (fun j x => g j x.2)
  refine ⟨a,?_,?_⟩
  · intro x e i
    simp [a,Fin.sum_univ_succ,hg]
  · intro v
    obtain ⟨x,hx⟩ := hi (fun j => (v j.succ).2)
    refine ⟨((v 0).1,x),?_⟩
    intro j
    cases j using Fin.cases with
    | zero => simp [a]
    | succ i => simp [a,hx]

theorem Emits.one (f : X → E → Word w (Fin 2)) :
    Emits 1 (fun x e i => (f x e i).val) := by
  refine ⟨fun _ => f, fun _ _ _ => by simp, fun v => ⟨v 0,?_⟩⟩
  intro i
  rw [Subsingleton.elim i 0]

variable [Fintype X] [Fintype E] {out : X → E → Word w ℕ}

theorem Emits.books (h : Emits t out) (hx : 0 < Fintype.card X) (hi : Function.Injective out) :
    ∃ M : Books t (Fintype.card E * w), ZeroError M ∧
      Fintype.card (Message M) = Fintype.card X := by
  obtain ⟨f,hf,hs⟩ := h
  let e : Fin (Fintype.card E * w) ≃ E × Fin w :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin E).symm (Equiv.refl _))
  let send (j : Fin t) (x : X) (i : Fin (Fintype.card E * w)) := f j x (e i).1 (e i).2
  let M : Books t (Fintype.card E * w) := fun j => univ.image (send j)
  let encode : X → Message M := fun x j => ⟨send j x, mem_image_of_mem _ (mem_univ x)⟩
  have he (x : X) (i) : output M (encode x) i = out x (e i).1 (e i).2 := (hf x _ _).symm
  have hin : Function.Injective (output M ∘ encode) := by
    intro x y hh
    apply hi
    funext a b
    have h' := congrFun hh (e.symm (a,b))
    simpa [Function.comp_def,he] using h'
  have hon : Function.Surjective encode := by
    intro y
    have hw (j) : ∃ x, send j x = (y j).val := by
      obtain ⟨x, _, eq⟩ := mem_image.mp (y j).property
      exact ⟨x,eq⟩
    choose v hv using hw
    obtain ⟨x,hx⟩ := hs v
    refine ⟨x,funext fun j => Subtype.ext ?_⟩
    change send j x = (y j).val
    rw [← hv j]
    funext i
    exact congrFun (congrFun (hx j) _) _
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hx
  refine ⟨M,⟨fun j => ⟨_,(encode x j).property⟩,?_⟩,
    (Fintype.card_congr (Equiv.ofBijective encode ⟨hin.of_comp, hon⟩)).symm⟩
  intro y z hyz
  obtain ⟨u, rfl⟩ := hon y
  obtain ⟨v, rfl⟩ := hon z
  exact congrArg encode (hin hyz)

theorem Emits.lower (h : Emits t out) (hx : 0 < Fintype.card X) (hi : Function.Injective out)
    (hn : 0 < Fintype.card E * w) : bit (Fintype.card X) / ((Fintype.card E:ℝ) * w) ≤ capacity t := by
  obtain ⟨M,he,hc⟩ := h.books hx hi
  have hh := lower_transfer hn M he
  rwa [rate_eq_log_card he, hc, Nat.cast_mul] at hh

end AdderBounds.Graph.Config
