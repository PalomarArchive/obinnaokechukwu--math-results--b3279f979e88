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
public import Patience.ButsonShortIntervalTheorem
public import Patience.ButsonShortIntervalPacketProduct
public import Patience.ButsonShortIntervalPacketCorrelations
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

namespace ButsonTowers.ShortIntervalPacket
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a b : ℕ}

abbrev LaurentMatrices (κ : Type*) [Fintype κ] [DecidableEq κ] :=
  AddMonoidAlgebra (Matrix κ κ ℚ) ℤ
local notation "L" => LaurentMatrices

def word (A : Fin a → Matrix ι ι ℚ) (k : ℤ) : L ι :=
  ∑ i, AddMonoidAlgebra.single (k*i.val) (A i)

def delay (k : ℤ) : L (ι×Fin 2) :=
  ∑ c : Fin 2, AddMonoidAlgebra.single (k*c.val) (colourProjection c)

private def doubleSeries (k : ℤ) : L ι →+* L ι :=
  AddMonoidAlgebra.mapDomainRingHom _ ((k • AddMonoidHom.id ℤ) : ℤ →+ ℤ)

private theorem scale_word (A : Fin a → Matrix ι ι ℚ) (k r : ℤ) :
    doubleSeries k (word A r)=word A (k*r) := by
  unfold word
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [doubleSeries,AddMonoidAlgebra.mapDomainRingHom,AddMonoidAlgebra.mapDomain_single,
    mul_assoc]

private theorem double_one_term (k : ℤ) (M : Matrix ι ι ℚ) :
    doubleSeries k (AddMonoidAlgebra.single 0 M)=AddMonoidAlgebra.single 0 M := by
  simp [doubleSeries,AddMonoidAlgebra.mapDomainRingHom,AddMonoidAlgebra.mapDomain_single]

private theorem product_word (A : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (B : Fin b → Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (k : ℤ) :
    word (productCoefficients A B) k=word A (k*(2*b))*delay (k*b)*word B k := by
  unfold word delay
  rw [←((productIndex a b).sum_comp (fun i : Fin (2*a*b) =>
    AddMonoidAlgebra.single (k*i.val) (productCoefficients A B i)))]
  simp only [Fintype.sum_prod_type,productCoefficients_at,productIndex_val,
    Finset.sum_mul,Finset.mul_sum,AddMonoidAlgebra.single_mul_single]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,c]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  push_cast
  ring

private theorem reverse_product_word (A : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (B : Fin b → Matrix (ι×Fin 2) (ι×Fin 2) ℚ) (k : ℤ) :
    word (fun i => (productCoefficients A B i).transpose) k =
      word (fun j => (B j).transpose) k * delay (k*b) *
        word (fun i => (A i).transpose) (k*(2*b)) := by
  unfold word delay
  rw [←((productIndex a b).sum_comp (fun i : Fin (2*a*b) =>
    AddMonoidAlgebra.single (k*i.val) (productCoefficients A B i).transpose))]
  simp only [Fintype.sum_prod_type,productCoefficients_at,productIndex_val,Matrix.transpose_mul,
    Finset.sum_mul,Finset.mul_sum,AddMonoidAlgebra.single_mul_single,colourProjection,
    Matrix.diagonal_transpose,Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring

theorem projection_mul (c d : Fin 2) :
    (colourProjection c : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)*colourProjection d=
      if c=d then colourProjection c else 0 := by
  rw [colourProjection,colourProjection,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e : c=d <;> by_cases f : i=j <;>
    simp [e,f]
  grind

omit [Fintype ι] in
theorem projections_sum :
    (colourProjection 0 : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)+colourProjection 1=1 := by
  ext ⟨i,c⟩ ⟨j,d⟩
  fin_cases c <;> fin_cases d <;> simp [colourProjection,Matrix.diagonal_apply,Matrix.one_apply]

theorem delay_norm (k : ℤ) : (delay (-k) : L (ι×Fin 2))*delay k=1 := by
  simp [delay,Fin.sum_univ_two,add_mul,mul_add,AddMonoidAlgebra.single_mul_single,
    projection_mul,←AddMonoidAlgebra.single_add,projections_sum,AddMonoidAlgebra.one_def]

theorem as_single (s : ℕ) : AddMonoidAlgebra.single (0 : ℤ)
    ((s:ℚ) • (1 : Matrix ι ι ℚ)) = (s : L ι) := by
  rw [Nat.cast_smul_eq_nsmul,nsmul_one,AddMonoidAlgebra.natCast_def]

private theorem raw_product_gram
    (A : Fin a → Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (B : Fin b → Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (hA : word (fun i => (A i).transpose) (-1)*word A 1=(2*a:ℕ))
    (hB : word (fun i => (B i).transpose) (-1)*word B 1=(2*b:ℕ)) :
    word (fun k => (productCoefficients A B k).transpose) (-1)*word (productCoefficients A B) 1=
      (2*(2*a*b):ℕ) := by
  have dA := congrArg (doubleSeries (2*(b:ℤ))) hA
  rw [map_mul,scale_word,scale_word,map_natCast] at dA
  rw [reverse_product_word,product_word]
  simp only [neg_one_mul,one_mul,mul_neg_one,mul_one] at dA ⊢
  rw [show ∀ X Y Z V J K : L (ι×Fin 2), X*Y*Z*(V*J*K)=X*Y*(Z*V)*(J*K) by
    intros; simp [mul_assoc],dA]
  -- Natural scalars commute past the two delays and the first B factor.
  rw [← Nat.cast_comm (2*a) (_*delay (-(b:ℤ))),mul_assoc,
    mul_assoc (word _ _) (delay _),←mul_assoc (delay _) (delay _),delay_norm,one_mul,hB,
    ← Nat.cast_mul]
  exact congrArg (fun m : ℕ => (m:L (ι×Fin 2))) (by ring)

def times (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun k := ⟨k.val,ZMod.val_lt k⟩
  invFun j := (j.val:ZMod n)
  left_inv := ZMod.natCast_zmod_val
  right_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)

theorem word_series [NeZero a] (F : Fin a → Matrix ι ι ℚ) :
    series (fun t => F (times a t))=word F 1 := by
  unfold series word
  apply Fintype.sum_equiv (times a)
  intro t
  simp [times]

theorem word_adjoint [NeZero a] (F : Fin a → Matrix ι ι ℚ) :
    adjointSeries (fun t => F (times a t))=word (fun i => (F i).transpose) (-1) := by
  unfold adjointSeries word
  apply Fintype.sum_equiv (times a)
  intro t
  simp [times]

theorem finite_gram {w : ℕ} [NeZero a] (s : Certificate a w) :
    let A := fun j => s.taps ((times a).symm j)
    word (fun i => (A i).transpose) (-1)*word A 1 = (2*a:ℕ) := by
  dsimp only
  rw [←word_adjoint,←word_series]
  simp only [Equiv.symm_apply_apply]
  rw [series_gram_of_lags _ _ s.energy s.lags,←as_single]
  push_cast
  rfl

theorem product_certificate {w : ℕ} [NeZero a] [NeZero b] (s : Certificate a w)
    (t : Certificate b w) (sc : ∀ j, twoColours (s.taps j).transpose)
    (tc : ∀ j, twoColours (t.taps j).transpose) :
    ∃ f : Certificate (2*a*b) w, ∀ k, twoColours (f.taps k).transpose := by
  let A := fun i => s.taps ((times a).symm i)
  let B := fun j => t.taps ((times b).symm j)
  let V := fun k => productCoefficients A B (times (2*a*b) k)
  have gram : adjointSeries V*series V=AddMonoidAlgebra.single 0 ((2*((2*a*b:ℕ):ℚ)) • 1) := by
    unfold V
    rw [word_adjoint,word_series,raw_product_gram A B (finite_gram s) (finite_gram t),←as_single]
    push_cast
    rfl
  have support (k) : twoColours (V k) ∧ twoColours (V k).transpose := by
    let p := (productIndex a b).symm (times (2*a*b) k)
    have ep : times (2*a*b) k=productIndex a b ((p.1.1,p.1.2),p.2) :=
      (Equiv.apply_symm_apply ..).symm
    dsimp only [V]
    rw [ep,productCoefficients_at,rational_projected_tap,productTap_transpose]
    exact ⟨productTap_colours _ _ (s.colours _) (t.colours _) _,
      productTap_colours _ _ (tc _) (sc _) _⟩
  refine ⟨⟨V,fun k => (support k).1,?_,?_⟩,fun k => (support k).2⟩
  · rw [←coeff_energy,gram]
    simp
  · intro d ne
    rw [←coeff_forward V d ne,gram,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne]
    exact_mod_cast ((ZMod.val_ne_zero d).mpr ne)

end
end ButsonTowers.ShortIntervalPacket

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalPacket ShortIntervalLengths

theorem packetAt_product {w a b : ℕ} (pa : PacketAt w a) (pb : PacketAt w b) :
    PacketAt w (2*a*b) := by
  obtain ⟨v,ap,rfl,s,sc⟩ := pa
  obtain ⟨u,bp,eq,t,tc⟩ := pb
  have : u=v := by omega
  subst u
  let _ := ap
  let _ := bp
  obtain ⟨f,fc⟩ := product_certificate s t sc tc
  exact ⟨v,inferInstance,rfl,f,fc⟩

theorem short_interval_from_smooth_and_insertion
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ} (smooth : ThreeSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) :=
  short_interval_from_smooth packetAt_product insert smooth

end ButsonTowers.ShortIntervalBound
