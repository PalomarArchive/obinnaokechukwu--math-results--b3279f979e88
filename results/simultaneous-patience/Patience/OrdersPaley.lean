module

public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paley sign matrices at odd powers of three
The orthogonality calculation uses an actual permutation of the field.
The matrix is bordered with ones, so normalization is built in. -/

open Matrix Finset
namespace Patience.Orders
noncomputable section
variable {F : Type*} [Fintype F] [Field F] [DecidableEq F]

public theorem char_sum_translate (ho : ringChar F ≠ 2) (a : F) :
    ∑ x : F, quadraticChar F (x-a) = 0 := by
  exact ((Equiv.subRight a).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero ho)

/-- Off-diagonal Paley inner product. The pole maps to one under the
total permutation z ↦ 1+(b-a)/(z-b), but has zero character-product weight. -/
public theorem char_corr (ho : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) = -1 := by
  let e : F ≃ F := ((Equiv.subRight b).trans (Equiv.inv F)).trans
    ((Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr hab.symm)).trans (Equiv.addLeft 1))
  have he (x : F) : e x = 1+(b-a)*(x-b)⁻¹ := rfl
  have hh (x : F) : quadraticChar F (x-a) * quadraticChar F (x-b) =
      quadraticChar F (e x) - (if x=b then 1 else 0) := by
    by_cases hx : x=b
    · simp [hx,he]
    · have hb := sub_ne_zero.mpr hx
      have hmul : (x-a)*(x-b) = e x*(x-b)^2 := by rw [he]; field_simp; ring
      rw [ite_eq_right hx,sub_zero,← map_mul,hmul,map_mul,quadraticChar_sq_one' hb,mul_one]
  simp_rw [hh]
  rw [Finset.sum_sub_distrib,e.sum_comp,quadraticChar_sum_zero ho]
  simp

public theorem char_sq_sum (a : F) :
    ∑ x : F, quadraticChar F (x-a)*quadraticChar F (x-a) = (Fintype.card F : ℤ)-1 := by
  have hh (x : F) : quadraticChar F (x-a)*quadraticChar F (x-a) = 1-(if x=a then 1 else 0) := by
    by_cases h : x=a
    · simp [h]
    · rw [ite_eq_right h, sub_zero,← sq,quadraticChar_sq_one (sub_ne_zero.mpr h)]
  simp_rw [hh]; simp [Finset.sum_sub_distrib]

/-- Reduced Paley block on the field: character differences with negative diagonal. -/
@[expose] public def reduced (x a : F) : ℤ := quadraticChar F (x-a) - if x=a then 1 else 0

public theorem reduced_sign (x a : F) : reduced x a = 1 ∨ reduced x a = -1 := by
  by_cases h : x=a
  · simp [reduced,h]
  · by_cases h1 : quadraticChar F (x-a) = 1
    · simp [reduced,h,h1]
    · simp [reduced,h, (quadraticChar_eq_neg_one_iff_not_one (sub_ne_zero.mpr h)).2 h1]

public theorem reduced_sum (ho : ringChar F ≠ 2) (a : F) : ∑ x : F, reduced x a = -1 := by
  simp only [reduced,Finset.sum_sub_distrib,char_sum_translate ho]; simp

public theorem reduced_dot (ho : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) (a b : F) :
    ∑ x : F, reduced x a * reduced x b = if a=b then (Fintype.card F : ℤ) else -1 := by
  have he (x : F) : reduced x a * reduced x b = quadraticChar F (x-a)*quadraticChar F (x-b)
      - (if x=b then quadraticChar F (x-a) else 0) - (if x=a then quadraticChar F (x-b) else 0)
      + (if x=a then (if x=b then 1 else 0) else 0) := by
    unfold reduced; split_ifs <;> ring
  simp_rw [he]; rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : a=b
  · subst b; rw [char_sq_sum]; simp
  · have hflip : quadraticChar F (b-a) = - quadraticChar F (a-b) := by
      rw [show b-a=(-1)*(a-b) by ring,map_mul,hneg,neg_one_mul]
    rw [char_corr ho h,hflip]; simp [h]

/-- Bordered matrix with both initial row and initial column already normalized. -/
@[expose] public def paley : Matrix (Option F) (Option F) ℤ := fun x a =>
  match x,a with
  | some y,some b => reduced y b
  | _,_ => 1

public theorem paley_sign (x a : Option F) : paley x a = 1 ∨ paley x a = -1 := by
  cases x <;> cases a <;> first | exact Or.inl rfl | exact reduced_sign _ _

public theorem paley_orthogonal (ho : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) :
    (paley (F := F) : Matrix _ _ ℤ)ᵀ * paley = (Fintype.card (Option F) : ℤ) • 1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  cases i <;> cases j <;> simp [paley,reduced_sum ho,reduced_dot ho hneg] <;> (try split_ifs) <;> omega

/-- A normalized integer sign table of order n. A shared distinguished row and
column are used, with all their entries equal to one. -/
@[expose] public def Available (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard ∧ ∃ a : Fin n, (∀ j, H a j = 1) ∧ (∀ i, H i a = 1)

public theorem available_of_table {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fintype.card ι = n) (H : Matrix ι ι ℤ) (a : ι)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (ho : Hᵀ*H = (Fintype.card ι : ℤ) • 1)
    (hr : ∀ j, H a j = 1) (hc : ∀ i, H i a = 1) : Available n := by
  let f := Fintype.equivFinOfCardEq e
  let _ : Nonempty ι := ⟨a⟩
  have hreg : IsRegular (Fintype.card ι : ℤ) := IsRegular.of_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  have ht : Hᵀ.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.2 (hs j i)) (by simpa using ho) hreg
  have hh : H.IsHadamard := by simpa using ht.conjTranspose
  exact ⟨Matrix.reindex f f H,hh.reindex f f,f a,
      fun j => by simpa [Matrix.reindex_apply] using hr (f.symm j),
      fun i => by simpa [Matrix.reindex_apply] using hc (f.symm i)⟩

/-- Every 3^(2j+1)+1 is an actual normalized Hadamard order. -/
public theorem available_three_odd (j : ℕ) : Available (3^(2*j+1)+1) := by
  let F := GaloisField 3 (2*j+1)
  let _ : Fintype F := Fintype.ofFinite F
  classical
  have hF : Fintype.card F = 3^(2*j+1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 (n := 2*j+1) (by omega)
  have hmod : 3^(2*j+1)%4=3 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.2 (by simp [FiniteField.isSquare_neg_one_iff,hF,hmod])
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  exact available_of_table (by simp only [Fintype.card_option, hF]) (paley (F := F)) none
    paley_sign (paley_orthogonal hchar hneg) (fun j => by cases j <;> rfl) (fun i => by cases i <;> rfl)

end
end Patience.Orders
