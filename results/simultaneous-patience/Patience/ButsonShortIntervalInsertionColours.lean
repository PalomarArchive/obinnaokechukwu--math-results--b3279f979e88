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
public import Patience.ButsonShortIntervalPacket
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! Colour bookkeeping for the two-block packet insertion. The output colour
is the sum modulo two of the colours in its two input factors. -/
namespace ButsonTowers.ShortIntervalPacket
open scoped Kronecker

abbrev PairAxis (ι κ : Type) := (ι × Fin 2) × (κ × Fin 2)
abbrev SideAxis (ι κ : Type) := PairAxis ι κ ⊕ PairAxis ι κ
abbrev Slots (ι κ : Type) := (ι × κ × Fin 2) ⊕ (ι × κ × Fin 2)

def xorColour {ι κ : Type} (j : PairAxis ι κ) : Fin 2 := j.1.2+j.2.2

def splitAxis (ι κ : Type) : Slots ι κ × Fin 2 ≃ SideAxis ι κ where
  toFun x := match x.1 with
    | .inl (i,j,b) => .inl ((i,b),(j,x.2-b))
    | .inr (i,j,b) => .inr ((i,b),(j,x.2-b))
  invFun x := match x with
    | .inl ((i,b),(j,d)) => (.inl (i,j,b),b+d)
    | .inr ((i,b),(j,d)) => (.inr (i,j,b),b+d)
  left_inv := by
    rintro ⟨(⟨i,j,b⟩|⟨i,j,b⟩),c⟩ <;> simp
  right_inv := by
    rintro (⟨⟨i,b⟩,⟨j,d⟩⟩|⟨⟨i,b⟩,⟨j,d⟩⟩) <;> simp

noncomputable def slotAxis (v u : ℕ) :
    Fin (2^(v+u+2)) ≃ Slots (Fin (2^v)) (Fin (2^u)) :=
  Fintype.equivOfCardEq (by simp [Slots,pow_add]; ring)

/-- Number all inserted packet columns with their XOR colour as the last coordinate. -/
noncomputable def insertionAxis (v u : ℕ) :
    Fin (2^(v+u+2)) × Fin 2 ≃
    (((Fin (2^v) × Fin 2) × (Fin (2^u) × Fin 2)) ⊕
      ((Fin (2^v) × Fin 2) × (Fin (2^u) × Fin 2))) :=
  ((slotAxis v u).prodCongr (Equiv.refl _)).trans (splitAxis _ _)

private theorem axis_colour (v u : ℕ) (x : Fin (2^(v+u+2)) × Fin 2) :
    Sum.elim xorColour xorColour (insertionAxis v u x)=x.2 := by
  rcases x with ⟨i,c⟩
  change Sum.elim xorColour xorColour (splitAxis _ _ (slotAxis v u i,c))=c
  rcases slotAxis v u i with ⟨a,d,b⟩|⟨a,d,b⟩ <;> simp [splitAxis,xorColour]

private def rawColours {α : Type} (M : Matrix α α ℚ) (colour : α → Fin 2) : Prop :=
  ∀ r c, ∃ j, colour j=c ∧ (M r j=1 ∨ M r j= -1) ∧
    ∀ k, colour k=c → k≠j → M r k=0

private theorem reindex_colours {α σ : Type} (M : Matrix α α ℚ) (colour : α → Fin 2)
    (e : σ × Fin 2 ≃ α) (hc : ∀ x, colour (e x)=x.2) (h : rawColours M colour) :
    twoColours (M.submatrix e e) := by
  intro row c
  obtain ⟨j,hj,hs,hz⟩ := h (e row) c
  have ce : (e.symm j).2=c := by simpa [←hc (e.symm j)] using hj
  have je : e ((e.symm j).1,c)=j := by rw [←ce]; simp
  refine ⟨(e.symm j).1,by simpa [Matrix.submatrix_apply,je] using hs,?_⟩
  intro k hk
  apply hz _ (hc (k,c))
  intro eqn
  apply hk
  have hpair := congrArg Prod.fst (e.injective (eqn.trans je.symm))
  exact hpair

private theorem left_tensor_colours {ι κ : Type} [DecidableEq κ]
    (A : Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (h : twoColours A) :
    rawColours (A ⊗ₖ (1 : Matrix (κ×Fin 2) (κ×Fin 2) ℚ)) xorColour := by
  intro ⟨i,j⟩ c
  obtain ⟨a,hs,hz⟩ := h i (c-j.2)
  refine ⟨((a,c-j.2),j),sub_add_cancel _ _,by simpa using hs,?_⟩
  rintro ⟨⟨k,d⟩,l⟩ hc hn
  by_cases eqn : j=l
  · subst l
    have hd : d=c-j.2 := eq_sub_iff_add_eq.mpr hc
    subst d
    have hk : k≠a := by rintro rfl; exact hn rfl
    simp [hz k hk]
  · simp [eqn]

private theorem right_tensor_colours {ι κ : Type} [DecidableEq ι]
    (A : Matrix (κ×Fin 2) (κ×Fin 2) ℚ) (h : twoColours A) :
    rawColours ((1 : Matrix (ι×Fin 2) (ι×Fin 2) ℚ) ⊗ₖ A) xorColour := by
  intro ⟨i,j⟩ c
  obtain ⟨a,hs,hz⟩ := h j (c-i.2)
  refine ⟨(i,(a,c-i.2)),by simp [xorColour],by simpa using hs,?_⟩
  rintro ⟨l,⟨k,d⟩⟩ hc hn
  by_cases eqn : i=l
  · subst l
    have hd : d=c-i.2 := eq_sub_iff_add_eq.mpr (by simpa [xorColour,add_comm] using hc)
    subst d
    have hk : k≠a := by rintro rfl; exact hn rfl
    simp [hz k hk]
  · simp [eqn]

private theorem diagonal_colours {α : Type} (M N : Matrix α α ℚ) (colour : α → Fin 2)
    (hm : rawColours M colour) (hn : rawColours N colour) :
    rawColours (Matrix.fromBlocks M 0 0 N) (Sum.elim colour colour) := by
  rintro (r|r) c
  · obtain ⟨j,hc,hs,hz⟩ := hm r c
    refine ⟨.inl j,hc,hs,?_⟩
    rintro (k|k) hk ne
    · exact hz k hk (fun e => ne (congrArg Sum.inl e))
    · rfl
  · obtain ⟨j,hc,hs,hz⟩ := hn r c
    refine ⟨.inr j,hc,hs,?_⟩
    rintro (k|k) hk ne
    · rfl
    · exact hz k hk (fun e => ne (congrArg Sum.inr e))

private theorem off_diagonal_colours {α : Type} (M N : Matrix α α ℚ) (colour : α → Fin 2)
    (hm : rawColours M colour) (hn : rawColours N colour) :
    rawColours (Matrix.fromBlocks 0 M N 0) (Sum.elim colour colour) := by
  intro r c
  obtain ⟨j,hc,hs,hz⟩ := diagonal_colours N M colour hn hm r.swap c
  have he (k) : Matrix.fromBlocks (0 : Matrix α α ℚ) M N 0 r k=
      Matrix.fromBlocks N 0 0 M r.swap k := by cases r <;> cases k <;> rfl
  exact ⟨j,hc,by simpa only [he] using hs,fun k h n => (he k).trans (hz k h n)⟩

theorem exterior_colours (v u : ℕ) (A D : Matrix (Fin (2^v) × Fin 2) (Fin (2^v) × Fin 2) ℚ)
    (ha : twoColours A) (hd : twoColours D) :
    twoColours ((Matrix.fromBlocks
      (A ⊗ₖ (1 : Matrix (Fin (2^u) × Fin 2) (Fin (2^u) × Fin 2) ℚ)) 0 0 (D ⊗ₖ 1)).submatrix
      (insertionAxis v u) (insertionAxis v u)) :=
  reindex_colours _ _ _ (axis_colour v u)
    (diagonal_colours _ _ _ (left_tensor_colours A ha) (left_tensor_colours D hd))

theorem middle_colours (v u : ℕ) (B D : Matrix (Fin (2^u) × Fin 2) (Fin (2^u) × Fin 2) ℚ)
    (hb : twoColours B) (hd : twoColours D) :
    twoColours ((Matrix.fromBlocks 0
      ((1 : Matrix (Fin (2^v) × Fin 2) (Fin (2^v) × Fin 2) ℚ) ⊗ₖ B) (1 ⊗ₖ D) 0).submatrix
      (insertionAxis v u) (insertionAxis v u)) :=
  reindex_colours _ _ _ (axis_colour v u)
    (off_diagonal_colours _ _ _ (right_tensor_colours B hb) (right_tensor_colours D hd))

end ButsonTowers.ShortIntervalPacket
