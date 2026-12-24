module
public import Patience.OrdersFieldWords

/-! # A bounded word test for square classes in the actual quotient
The test multiplies coefficient vectors over F₃. The multiplier reducing a
square modulo a monic degree-a modulus always has degree less than a. -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Polynomial Finset

def squareWitness {a : ℕ} (m x y t : Word a) : Bool :=
  decide (∀ i : Fin (2*a+1),
    productCoeff (lower y) (lower y) i =
      lower x i + productCoeff (monicCoeff m) (lower t) i)

def squareBit {a : ℕ} (m x : Word a) : Bool :=
  (words a).any fun y => (words a).any fun t => squareWitness m x y t

theorem raw_natDegree {a : ℕ} (ha : 0<a) (w : Word a) : (rawPoly w).natDegree < a := by
  by_cases h : rawPoly w=0
  · simpa [h] using ha
  · exact (natDegree_lt_iff_degree_lt h).mpr (raw_degree w)

theorem squareWitness_iff {a : ℕ} (ha : 0<a) (m x y t : Word a) :
    squareWitness m x y t = true ↔ rawPoly y*rawPoly y = rawPoly x +(poly m).val*rawPoly t := by
  rw [squareWitness,decide_eq_true_eq]
  have hy := natDegree_mul_le (p:=rawPoly y) (q:=rawPoly y)
  have ht := natDegree_mul_le (p:=(poly m).val) (q:=rawPoly t)
  rw [(poly m).property.2] at ht
  have hh := natDegree_add_le (rawPoly x) ((poly m).val*rawPoly t)
  have hx := raw_natDegree ha x
  have hy' := raw_natDegree ha y
  have ht' := raw_natDegree ha t
  constructor
  · intro h; ext i
    by_cases hi : i < 2*a+1
    · rw [productCoeff_poly,coeff_add,productCoeff_poly,raw_coeff,
        funext (raw_coeff y),funext (raw_coeff t),funext (word_coeff m)]
      exact h ⟨i,hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  · intro h i
    rw [←funext (raw_coeff y),←funext (word_coeff m),←funext (raw_coeff t),←raw_coeff,←productCoeff_poly,
      ←productCoeff_poly,←coeff_add,h]

theorem squareBit_correct {a : ℕ} (ha : 0<a) (m x : Word a) :
    squareBit m x=true ↔ IsSquare (liftWord m x) := by
  simp only [squareBit,List.any_eq_true,words_mem,true_and,squareWitness_iff ha]
  constructor
  · rintro ⟨y,t,he⟩
    refine ⟨liftWord m y,?_⟩
    rw [liftWord,liftWord,←map_mul,he,map_add,map_mul]
    simp
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (lift_bijective m).surjective z
    have hdiv : (poly m).val ∣ rawPoly y*rawPoly y-rawPoly x := by
      apply AdjoinRoot.mk_eq_mk.mp
      rw [map_mul]; exact hz.symm
    obtain ⟨p,hp⟩ := hdiv
    have hy := natDegree_mul_le (p:=rawPoly y) (q:=rawPoly y)
    have hs := natDegree_sub_le (rawPoly y*rawPoly y) (rawPoly x)
    rw [hp] at hs
    have hx := raw_natDegree ha x
    have hy' := raw_natDegree ha y
    have hdeg : p.degree<a := by
      by_cases hzero : p=0
      · simp [hzero]
      · rw [natDegree_mul (poly m).property.1.ne_zero hzero,(poly m).property.2] at hs
        exact (natDegree_lt_iff_degree_lt hzero).mp (by omega)
    obtain ⟨t,ht⟩ := exists_raw hdeg
    refine ⟨y,t,?_⟩
    rw [ht,←hp]; abel

theorem square_candidate_count (a : ℕ) : (words a).length*(words a).length = (3^a)^2 := by
  rw [words_length,pow_two]

end Patience.Orders.FieldSearch
