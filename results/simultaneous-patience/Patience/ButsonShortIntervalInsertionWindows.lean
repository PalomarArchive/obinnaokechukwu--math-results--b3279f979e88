module
/-
Adapted from Butson Towers, commit 6e57f674312be145bea45dc99ca57f6bf7a66183.
MIT License

Copyright (c) 2020 Sasha Kolpakov
Copyright (c) 2026 OpenAI

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import Patience.ButsonShortIntervalProductClosure
public import Patience.ButsonShortIntervalLaurentMatrix

@[expose] public section

/-! The two exterior windows and the intervening packet in the insertion formula. -/

namespace ButsonTowers.ShortIntervalPacket
noncomputable section
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a b : ℕ}

def windowIndex (a b : ℕ) : Fin a ⊕ (Fin b ⊕ Fin a) ≃ Fin (2*a+b) :=
  ((Equiv.sumCongr (.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))

def windowPaste {α : Type*} (A : Fin a → α) (B : Fin b → α) (C : Fin a → α)
    (j : Fin (2*a+b)) : α :=
  Sum.elim A (Sum.elim B C) ((windowIndex a b).symm j)

@[simp] theorem windowPaste_left {α : Type*} (A : Fin a → α) (B : Fin b → α) (C : Fin a → α)
    (i : Fin a) : windowPaste A B C (windowIndex a b (.inl i))=A i := by
  simp [windowPaste]

@[simp] theorem windowPaste_middle {α : Type*} (A : Fin a → α) (B : Fin b → α) (C : Fin a → α)
    (i : Fin b) : windowPaste A B C (windowIndex a b (.inr (.inl i)))=B i := by
  simp [windowPaste]

@[simp] theorem windowPaste_right {α : Type*} (A : Fin a → α) (B : Fin b → α) (C : Fin a → α)
    (i : Fin a) : windowPaste A B C (windowIndex a b (.inr (.inr i)))=C i := by
  simp [windowPaste]

theorem windowIndex_left_val (i : Fin a) :
    (windowIndex a b (.inl i)).val=i.val := rfl

theorem windowIndex_middle_val (i : Fin b) :
    (windowIndex a b (.inr (.inl i))).val=a+i.val := rfl

theorem windowIndex_right_val (i : Fin a) :
    (windowIndex a b (.inr (.inr i))).val=a+(b+i.val) := rfl

@[simp] theorem windowRev_left (i : Fin a) :
    (windowIndex a b (.inl i)).rev=windowIndex a b (.inr (.inr i.rev)) := by
  apply Fin.ext
  rw [Fin.val_rev,windowIndex_left_val,windowIndex_right_val,Fin.val_rev]
  omega

@[simp] theorem windowRev_middle (i : Fin b) :
    (windowIndex a b (.inr (.inl i))).rev=windowIndex a b (.inr (.inl i.rev)) := by
  apply Fin.ext
  rw [Fin.val_rev,windowIndex_middle_val,windowIndex_middle_val,Fin.val_rev]
  omega

@[simp] theorem windowRev_right (i : Fin a) :
    (windowIndex a b (.inr (.inr i))).rev=windowIndex a b (.inl i.rev) := by
  apply Fin.ext
  rw [Fin.val_rev,windowIndex_right_val,windowIndex_left_val,Fin.val_rev]
  omega

private abbrev mono (k : ℤ) (M : Matrix ι ι ℚ) : LaurentMatrices ι :=
  AddMonoidAlgebra.single k M

private theorem paste_word (A : Fin a → Matrix ι ι ℚ) (B : Fin b → Matrix ι ι ℚ)
    (C : Fin a → Matrix ι ι ℚ) (k : ℤ) :
    word (windowPaste A B C) k = word A k + (mono (k*a) 1*word B k +
      mono (k*(a+b)) 1*word C k) := by
  unfold word
  rw [←(windowIndex a b).sum_comp]
  simp only [Fintype.sum_sum_type,windowPaste_left,windowPaste_middle,windowPaste_right,
    windowIndex_left_val,windowIndex_middle_val,windowIndex_right_val,Finset.mul_sum,
    mono,AddMonoidAlgebra.single_mul_single,one_mul,Nat.cast_add,mul_add,add_assoc]

private theorem paste_map {α β : Type*} (g : α → β)
    (A : Fin a → α) (B : Fin b → α) (C : Fin a → α) :
    (fun i => g (windowPaste A B C i)) = windowPaste (g ∘ A) (g ∘ B) (g ∘ C) := by
  funext i
  obtain ⟨t,rfl⟩ := (windowIndex a b).surjective i
  rcases t with i | (j | k) <;> simp

private theorem mul_word (M : Matrix ι ι ℚ) (A : Fin a → Matrix ι ι ℚ) (k : ℤ) (t : ℤ) :
    mono t M * word A k = ∑ i : Fin a, mono (t+k*i.val) (M*A i) := by
  simp [word,Finset.mul_sum,mono,AddMonoidAlgebra.single_mul_single]

private theorem word_mul (M : Matrix ι ι ℚ) (A : Fin a → Matrix ι ι ℚ) (k : ℤ) (t : ℤ) :
    word A k * mono t M = ∑ i : Fin a, mono (t+k*i.val) (A i*M) := by
  simp [word,Finset.sum_mul,mono,AddMonoidAlgebra.single_mul_single,add_comm]

private theorem word_zero (k : ℤ) : word (fun _ : Fin a => (0 : Matrix ι ι ℚ)) k=0 := by
  simp [word]

def exteriorWindow (b : ℕ) (C : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (V : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ) :=
  windowPaste (fun i => C*colourProjection 0*V i) (fun _ : Fin b => 0)
    (fun i => C*colourProjection 1*V i)

def middleWindow (a : ℕ) (W : Fin b → Matrix ι ι ℚ) :=
  windowPaste (fun _ : Fin a => 0) W (fun _ => 0)

private theorem exterior_word (C : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (V : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (b : ℕ) (k : ℤ) :
    word (exteriorWindow b C V) k = mono 0 C * delay (k*(a+b)) * word V k := by
  rw [exteriorWindow,paste_word,word_zero,mul_zero,zero_add]
  simp only [delay,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
    mul_zero,mul_one,mul_add,add_mul,mono,AddMonoidAlgebra.single_mul_single,zero_add]
  rw [mul_word,mul_word,mul_word]
  simp [word,mono]

private theorem exterior_adjoint_word (C : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (V : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (b : ℕ) (k : ℤ) :
    word (fun i => (exteriorWindow b C V i).transpose) k =
      word (fun i => (V i).transpose) k * delay (k*(a+b)) * mono 0 C.transpose := by
  unfold exteriorWindow
  rw [paste_map,paste_word]
  simp only [Function.comp_def,Matrix.transpose_zero,word_zero,mul_zero,zero_add,
    Matrix.transpose_mul,colourProjection,Matrix.diagonal_transpose]
  simp only [delay,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
    mul_zero,mul_one,mul_add,add_mul,mul_assoc,mono,AddMonoidAlgebra.single_mul_single,
    add_zero]
  rw [word_mul,word_mul,mul_word]
  simp [word,mono,colourProjection]

private theorem middle_word (a : ℕ) (W : Fin b → Matrix ι ι ℚ) (k : ℤ) :
    word (middleWindow a W) k = mono (k*a) 1*word W k := by
  rw [middleWindow,paste_word,word_zero]
  simp

private theorem middle_adjoint_word (a : ℕ) (W : Fin b → Matrix ι ι ℚ) (k : ℤ) :
    word (fun i => (middleWindow a W i).transpose) k =
      word (fun i => (W i).transpose) k*mono (k*a) 1 := by
  unfold middleWindow
  rw [paste_map,paste_word]
  simp only [Function.comp_def,Matrix.transpose_zero,word_zero,mul_zero,add_zero,zero_add]
  rw [mul_word,word_mul]
  simp

theorem middle_gram (a : ℕ) (W : Fin b → Matrix ι ι ℚ)
    (hw : word (fun i => (W i).transpose) (-1)*word W 1 = (2*b:ℕ)) :
    word (fun i => (middleWindow a W i).transpose) (-1)*word (middleWindow a W) 1 =
      laurentScalar (2*(b:ℚ)) := by
  rw [middle_adjoint_word,middle_word]
  simp only [neg_one_mul,one_mul]
  rw [mul_assoc,←mul_assoc (mono _ _),AddMonoidAlgebra.single_mul_single,neg_add_cancel,
    one_mul,← AddMonoidAlgebra.one_def,one_mul,hw]
  unfold laurentScalar
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (as_single (ι:=ι) (2*b)).symm

theorem exterior_gram (C : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (V : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (b : ℕ)
    (hc : C.transpose*C=(2:ℚ) • 1)
    (hv : word (fun i => (V i).transpose) (-1)*word V 1 = (2*a:ℕ)) :
    word (fun i => (exteriorWindow b C V i).transpose) (-1) * word (exteriorWindow b C V) 1 =
      laurentScalar (4*(a:ℚ)) := by
  rw [exterior_word,exterior_adjoint_word]
  simp only [neg_one_mul,one_mul]
  rw [show ∀ A B D E F G : LaurentMatrices (ι×Fin 2),
      A*B*D*(E*F*G) = A*B*(D*E)*(F*G) by intros; simp [mul_assoc]]
  rw [AddMonoidAlgebra.single_mul_single,zero_add,hc,←Nat.cast_ofNat (R:=ℚ) (n:=2),as_single,
    ←Nat.cast_comm 2 (_*delay _),mul_assoc,mul_assoc (word _ _) (delay _),
    ←mul_assoc (delay _) (delay _),delay_norm,one_mul,hv,←Nat.cast_mul]
  unfold laurentScalar
  rw [show 2*(2*a)=4*a by omega]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (as_single (ι:=ι×Fin 2) (4*a)).symm

end
end ButsonTowers.ShortIntervalPacket
