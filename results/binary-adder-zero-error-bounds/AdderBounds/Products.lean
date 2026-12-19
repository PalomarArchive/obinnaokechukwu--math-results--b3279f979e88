module

public import AdderBounds.Product
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! # Two- and three-factor Cartesian transfer -/
noncomputable section
namespace AdderBounds.Graph
variable {A B C : Type} {n : ℕ}

def plus2 (a : A → Word n (Fin 2)) (b : B → Word n (Fin 2)) (x : A × B) : Word n ℕ :=
  fun j => (a x.1 j).val + (b x.2 j).val

def plus3 (a : A → Word n (Fin 2)) (b : B → Word n (Fin 2)) (c : C → Word n (Fin 2))
    (x : A × B × C) : Word n ℕ :=
  fun j => (a x.1 j).val + (b x.2.1 j).val + (c x.2.2 j).val

private def duo {P : Fin 2 → Sort*} (a : P 0) (b : P 1) : (i : Fin 2) → P i
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b

private def trio {P : Fin 3 → Sort*} (a : P 0) (b : P 1) (c : P 2) : (i : Fin 3) → P i
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c

variable [fa : Fintype A] [fb : Fintype B] [fc : Fintype C]

theorem binary2 (a : A → Word n (Fin 2)) (b : B → Word n (Fin 2))
    (h : Function.Injective (plus2 a b)) (hp : 0 < Fintype.card A * Fintype.card B) :
    ∃ M : Books 2 n, ZeroError M ∧
      Fintype.card (Message M) = Fintype.card A * Fintype.card B := by
  let L := duo (P := fun _ => Type) A B
  let : ∀ i, Fintype (L i) := duo (P := fun i => Fintype (L i))
    fa fb
  let e := duo (P := fun i => L i → Word n (Fin 2)) a b
  have hsize : (∏ i, Fintype.card (L i)) = Fintype.card A * Fintype.card B := by
    rw [Fin.prod_univ_two]
    rfl
  have hne : Nonempty (∀ i, L i) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_pi, hsize]
    exact hp)
  have hsum (x : ∀ i, L i) : encoded e x = plus2 a b (x 0,x 1) := by
    funext j
    rw [encoded, Fin.sum_univ_two]
    rfl
  have hi : Function.Injective (encoded e) := by
    intro x y he
    rw [hsum, hsum] at he
    have hxy := h he
    funext i
    fin_cases i
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  obtain ⟨hz,hc⟩ := encoded_product e hne hi
  exact ⟨_,hz,hc.trans hsize⟩

theorem binary3 (a : A → Word n (Fin 2)) (b : B → Word n (Fin 2)) (c : C → Word n (Fin 2))
    (h : Function.Injective (plus3 a b c))
    (hp : 0 < Fintype.card A * Fintype.card B * Fintype.card C) :
    ∃ M : Books 3 n, ZeroError M ∧
      Fintype.card (Message M) = Fintype.card A * Fintype.card B * Fintype.card C := by
  let L := trio (P := fun _ => Type) A B C
  let : ∀ i, Fintype (L i) := trio (P := fun i => Fintype (L i))
    fa fb fc
  let e := trio (P := fun i => L i → Word n (Fin 2)) a b c
  have hsize : (∏ i, Fintype.card (L i)) = Fintype.card A * Fintype.card B * Fintype.card C := by
    rw [Fin.prod_univ_three]
    rfl
  have hne : Nonempty (∀ i, L i) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_pi, hsize]
    exact hp)
  have hsum (x : ∀ i, L i) : encoded e x = plus3 a b c (x 0,x 1,x 2) := by
    funext j
    rw [encoded, Fin.sum_univ_three]
    rfl
  have hi : Function.Injective (encoded e) := by
    intro x y he
    rw [hsum, hsum] at he
    have hxy := h he
    funext i
    fin_cases i
    · exact congrArg Prod.fst hxy
    · exact congrArg (fun p => p.2.1) hxy
    · exact congrArg (fun p => p.2.2) hxy
  obtain ⟨hz,hc⟩ := encoded_product e hne hi
  exact ⟨_,hz,hc.trans hsize⟩

end AdderBounds.Graph
