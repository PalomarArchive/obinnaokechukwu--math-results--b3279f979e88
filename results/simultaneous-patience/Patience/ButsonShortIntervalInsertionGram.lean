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
public import Patience.ButsonShortIntervalInsertionTap

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket
noncomputable section
open scoped Kronecker
private abbrev ScalarLaurent := AddMonoidAlgebra ℚ ℤ
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}

private def mon (k : ℤ) : ScalarLaurent := AddMonoidAlgebra.single k 1

private def wm (A : Fin n → Matrix ι ι ℚ) (k : ℤ) : Matrix ι ι ScalarLaurent :=
  laurentEntriesHom (word A k)

private theorem single_entry (k : ℤ) (A : Matrix ι ι ℚ) (i j : ι) :
    laurentEntriesHom (AddMonoidAlgebra.single k A) i j = AddMonoidAlgebra.single k (A i j) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext t
  change (laurentEntries (AddMonoidAlgebra.single k A) i j).coeff t=_
  rw [laurentEntries_coeff]
  by_cases e : k=t <;> simp [e]

private theorem wm_entry (A : Fin n → Matrix ι ι ℚ) (k : ℤ) (i j : ι) :
    wm A k i j = ∑ v, AddMonoidAlgebra.single (k*v.val) (A v i j) := by
  simp only [wm,word,map_sum,Matrix.sum_apply,single_entry]

private theorem wm_neg (A : Fin n → Matrix ι ι ℚ) (k : ℤ) :
    wm (fun v => -A v) k = -wm A k := by
  ext i j : 1
  simp [wm_entry]

private theorem wm_rev (A : Fin n → Matrix ι ι ℚ) (k : ℤ) :
    wm (fun v => A v.rev) k = mon (k*(n-1:ℤ)) • wm A (-k) := by
  ext i j : 1
  rw [wm_entry,Matrix.smul_apply,smul_eq_mul,wm_entry,Finset.mul_sum,
    ←Equiv.sum_comp Fin.revPerm (fun v : Fin n => AddMonoidAlgebra.single (k*v.val) (A v.rev i j))]
  apply Finset.sum_congr rfl
  intro v _
  change AddMonoidAlgebra.single (k*(v.rev.val:ℤ)) (A v.rev.rev i j) =
    AddMonoidAlgebra.single (k*((n:ℤ)-1)) (1:ℚ) * AddMonoidAlgebra.single ((-k)*v.val) (A v i j)
  simp only [Fin.rev_rev,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  have h : (v.rev.val:ℤ)=(n:ℤ)-1-v.val := by
    have hv := v.isLt
    rw [Fin.val_rev]
    omega
  rw [h]
  ring

private theorem wm_left (A : Fin n → Matrix ι ι ℚ) (k : ℤ) :
    wm (fun v => A v ⊗ₖ (1 : Matrix κ κ ℚ)) k =
      wm A k ⊗ₖ (1 : Matrix κ κ ScalarLaurent) := by
  ext ⟨i,j⟩ ⟨i',j'⟩ : 1
  by_cases e : j=j' <;> simp [wm_entry,e]

private theorem wm_right (A : Fin n → Matrix κ κ ℚ) (k : ℤ) :
    wm (fun v => (1 : Matrix ι ι ℚ) ⊗ₖ A v) k =
      (1 : Matrix ι ι ScalarLaurent) ⊗ₖ wm A k := by
  ext ⟨i,j⟩ ⟨i',j'⟩ : 1
  by_cases e : i=i' <;> simp [wm_entry,e]

private theorem wm_blocks (A B C D : Fin n → Matrix ι ι ℚ) (k : ℤ) :
    wm (fun v => Matrix.fromBlocks (A v) (B v) (C v) (D v)) k =
      Matrix.fromBlocks (wm A k) (wm B k) (wm C k) (wm D k) := by
  ext (i|i) (j|j) : 1 <;> simp [wm_entry]

private theorem scalar_entries (a : ℚ) :
    laurentEntriesHom (laurentScalar a : LaurentMatrices ι) =
      (AddMonoidAlgebra.single 0 a : ScalarLaurent) • 1 := by
  ext i j : 1
  by_cases e : i=j <;> simp [laurentScalar,single_entry,e]

private theorem insert_forward (E : Fin n → Matrix ι ι ℚ) (W : Fin n → Matrix κ κ ℚ) (k : ℤ) :
    wm (insertionTap E W) k = Matrix.fromBlocks (wm E k ⊗ₖ 1) (1 ⊗ₖ wm W k)
      (-(mon (k*(n-1:ℤ)) • (1 ⊗ₖ wm (fun v => (W v).transpose) (-k))))
      (mon (k*(n-1:ℤ)) • (wm (fun v => (E v).transpose) (-k) ⊗ₖ 1)) := by
  unfold insertionTap
  rw [wm_blocks,wm_left,wm_right,wm_neg]
  have bot := wm_rev (fun v => (1 : Matrix ι ι ℚ) ⊗ₖ (W v).transpose) k
  have diag := wm_rev (fun v => (E v).transpose ⊗ₖ (1 : Matrix κ κ ℚ)) k
  rw [bot,diag,wm_right,wm_left]

private theorem insert_reverse (E : Fin n → Matrix ι ι ℚ) (W : Fin n → Matrix κ κ ℚ) (k : ℤ) :
    wm (fun v => (insertionTap E W v).transpose) k =
      Matrix.fromBlocks (wm (fun v => (E v).transpose) k ⊗ₖ 1)
        (-(mon (k*(n-1:ℤ)) • (1 ⊗ₖ wm W (-k))))
        (1 ⊗ₖ wm (fun v => (W v).transpose) k)
        (mon (k*(n-1:ℤ)) • (wm E (-k) ⊗ₖ 1)) := by
  have tt (v : Fin n) : (insertionTap E W v).transpose=Matrix.fromBlocks
      ((E v).transpose ⊗ₖ (1 : Matrix κ κ ℚ)) (-((1 : Matrix ι ι ℚ) ⊗ₖ W v.rev))
      ((1 : Matrix ι ι ℚ) ⊗ₖ (W v).transpose) (E v.rev ⊗ₖ (1 : Matrix κ κ ℚ)) := by
    rw [insertionTap,Matrix.fromBlocks_transpose]
    congr 1 <;> apply Matrix.ext <;> rintro ⟨i,j⟩ ⟨i',j'⟩ <;>
      simp [Matrix.transpose_apply,Matrix.one_apply,eq_comm]
  simp_rw [tt]
  rw [wm_blocks,wm_left,wm_right,wm_neg]
  have bot := wm_rev (fun v => (1 : Matrix ι ι ℚ) ⊗ₖ W v) k
  have diag := wm_rev (fun v => E v ⊗ₖ (1 : Matrix κ κ ℚ)) k
  rw [bot,diag,wm_right,wm_left]

/-- The two tensor factors commute in the cross terms. Multiplying the two block
matrices cancels the reversal delays and adds the two scalar Gram values. -/
theorem insertion_block_gram {R : Type*} [CommRing R]
    (A Ap : Matrix ι ι R) (B Bp : Matrix κ κ R) (u v a b : R)
    (cancel : u*v=1) (gA : Ap*A=a • 1) (rA : A*Ap=a • 1)
    (gB : Bp*B=b • 1) (rB : B*Bp=b • 1) :
    Matrix.fromBlocks (Ap ⊗ₖ (1 : Matrix κ κ R)) (-(u • ((1 : Matrix ι ι R) ⊗ₖ B)))
      ((1 : Matrix ι ι R) ⊗ₖ Bp) (u • (A ⊗ₖ (1 : Matrix κ κ R))) *
    Matrix.fromBlocks (A ⊗ₖ (1 : Matrix κ κ R)) ((1 : Matrix ι ι R) ⊗ₖ B)
      (-(v • ((1 : Matrix ι ι R) ⊗ₖ Bp))) (v • (Ap ⊗ₖ (1 : Matrix κ κ R))) =
      (a+b) • 1 := by
  have vu : v*u=1 := by simpa only [mul_comm v u] using cancel
  rw [Matrix.fromBlocks_multiply]
  simp only [neg_mul,mul_neg,neg_neg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←mul_assoc v u,vu,one_mul,one_smul,←Matrix.mul_kronecker_mul,mul_one,one_mul,gA,rA,gB,rB,
    Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,add_neg_cancel]
  rw [←add_smul,←add_smul,add_comm b a]
  simpa only [Matrix.fromBlocks_smul,smul_zero] using
    congrArg (fun X : Matrix ((ι×κ) ⊕ (ι×κ)) ((ι×κ) ⊕ (ι×κ)) R => (a+b) • X)
      (Matrix.fromBlocks_one (l:=ι×κ) (m:=ι×κ) (α:=R))

private theorem wm_gram {X Y : Fin n → Matrix ι ι ℚ}
    {r k : ℤ} {a : ℚ} (h : word X r * word Y k=laurentScalar a) :
    wm X r * wm Y k=(AddMonoidAlgebra.single 0 a : ScalarLaurent) • 1 := by
  simpa only [wm,map_mul,scalar_entries] using congrArg laurentEntriesHom h

set_option maxHeartbeats 1200000 in
/-- Aperiodic Gram of the literal forward and reversed insertion taps.
The padded exterior and middle arrays may have different native widths. -/
theorem insertion_word_gram (E : Fin n → Matrix ι ι ℚ) (W : Fin n → Matrix κ κ ℚ)
    {α β : ℚ}
    (eg : word (fun i => (E i).transpose) (-1) * word E 1=laurentScalar α)
    (wg : word (fun i => (W i).transpose) (-1) * word W 1=laurentScalar β)
    (ha : α≠0) (hb : β≠0) :
    word (fun i => (insertionTap E W i).transpose) (-1) * word (insertionTap E W) 1 =
      laurentScalar (α+β) := by
  apply laurentEntries_injective
  rw [map_mul,scalar_entries]
  change wm (fun i => (insertionTap E W i).transpose) (-1) * wm (insertionTap E W) 1=_
  rw [insert_reverse,insert_forward]
  simp only [neg_neg,neg_one_mul,one_mul,AddMonoidAlgebra.single_add]
  have unit : mon (-(n-1:ℤ))*mon (n-1:ℤ)=1 := by
    simp [mon,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  exact insertion_block_gram (wm E 1) (wm (fun i => (E i).transpose) (-1))
    (wm W 1) (wm (fun i => (W i).transpose) (-1)) _ _ _ _ unit
    (wm_gram (X:=fun i => (E i).transpose) (Y:=E) (r:=(-1)) (k:=1) (a:=α) eg)
    (wm_gram (X:=E) (Y:=fun i => (E i).transpose) (r:=1) (k:=(-1)) (a:=α)
      (reverse_laurent_gram ha eg))
    (wm_gram (X:=fun i => (W i).transpose) (Y:=W) (r:=(-1)) (k:=1) (a:=β) wg)
    (wm_gram (X:=W) (Y:=fun i => (W i).transpose) (r:=1) (k:=(-1)) (a:=β)
      (reverse_laurent_gram hb wg))

end
end ButsonTowers.ShortIntervalPacket
