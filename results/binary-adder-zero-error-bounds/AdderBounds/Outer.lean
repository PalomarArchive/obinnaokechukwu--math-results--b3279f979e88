module

public import AdderBounds.Inverses
public import AdderBounds.Cartesian
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The remaining disjoint-switch products
Each free coordinate in the auxiliary record is a different sender.
The recombination witnesses verify their full independent choice.
-/
noncomputable section
namespace AdderBounds.Graph.Config
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (g h : E → Edge V) (z s : V → ℤ)
abbrev SixInput := DualInput g h z s 0 3 Free6 (A:=Fin 4)
abbrev EightInput := DualInput g h z s 0 7 Free8 (A:=Fin 8)
theorem six_emits : Emits 6 (dualOut g h z s 0 3 out6) := by
  let send : Fin 6 → SixInput g h z s → E → Word 4 Bit :=
    ![fun x e => a6 (x.1.1 e) (flags (leftBook g h 0 3 x.1) e) (flags (rightBook g h 0 3 x.1) e),
      fun x e => b7 (x.2.2.2 e).1,
      fun x e => c6 (x.2.1.val e),
      fun x e => e7 (x.2.2.1.val e),
      fun x e => f7 (x.2.2.2 e).2.1,
      fun x e => g7 (x.2.2.2 e).2.2]
  refine ⟨send,?_,?_⟩
  · intro x e i
    simp [send,Fin.sum_univ_succ,dualOut,out6]
  · intro v
    refine ⟨((v 0).1, (v 2).2.1, (v 3).2.2.1, fun e =>
      (((v 1).2.2.2 e).1, ((v 4).2.2.2 e).2.1, ((v 5).2.2.2 e).2.2)),?_⟩
    intro j
    fin_cases j <;> rfl

theorem eight_emits : Emits 8 (dualOut g h z s 0 7 out8) := by
  let send : Fin 8 → EightInput g h z s → E → Word 6 Bit :=
    ![fun x e => a8 (x.1.1 e) (flags (leftBook g h 0 7 x.1) e) (flags (rightBook g h 0 7 x.1) e),
      fun x e => b8 (x.2.2.2 e).1,
      fun x e => c8 (x.2.1.val e),
      fun x e => d8 (x.2.2.2 e).2.1,
      fun x e => e8 (x.2.2.2 e).2.2.1,
      fun x e => f8 (x.2.2.2 e).2.2.2.1,
      fun x e => g8 (x.2.2.1.val e),
      fun x e => h8 (x.2.2.2 e).2.2.2.2]
  refine ⟨send,?_,?_⟩
  · intro x e i
    simp [send,Fin.sum_univ_succ,dualOut,out8]
  · intro v
    refine ⟨((v 0).1, (v 2).2.1, (v 6).2.2.1, fun e =>
      (((v 1).2.2.2 e).1, ((v 3).2.2.2 e).2.1, ((v 4).2.2.2 e).2.2.1,
       ((v 5).2.2.2 e).2.2.2.1, ((v 7).2.2.2 e).2.2.2.2)),?_⟩
    intro j
    fin_cases j <;> rfl

theorem dual_card {A C : Type} [DecidableEq A] [Fintype A] [Fintype C] (i j : A) :
    Fintype.card (DualInput g h z s i j C) =
      Fintype.card (Twin g h {i} {j}) * (scores g z).card * (scores h s).card *
      (Fintype.card C)^Fintype.card E := by
  simp only [DualInput,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,mul_assoc]

theorem free6_card : Fintype.card Free6 = 16 := by simp [Free6]
theorem free8_card : Fintype.card Free8 = 256 := by simp [Free8]
end AdderBounds.Graph.Config
