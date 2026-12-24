module
public import Patience.OrdersFieldOracle
public import Patience.Orders36

/-! # Numeric addresses for the three kinds of tensor factors
The ternary digits are read by Euclidean division. The special conference
factor uses an exhaustive square test on seventeen residues, a fixed cost. -/
@[expose] public section
namespace Patience.Orders.Query
open Matrix FieldSearch

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℤ) (hs : ∀ i j,H i j=1 ∨ H i j= -1)
    (hg : Hᵀ*H=(Fintype.card ι : ℤ) • 1) : H.IsHadamard := by
  have hreg : IsRegular (Fintype.card ι : ℤ) := IsRegular.of_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  have ht : Hᵀ.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.2 (hs j i)) (by simpa using hg) hreg
  simpa using ht.conjTranspose

def wordIndex (a : ℕ) : Word a ≃ Fin (3^a) := finFunctionFinEquiv

def decodeWord (a : ℕ) : Fin (3^a+1) ≃ Option (Word a) :=
  (finSuccEquiv _).trans (wordIndex a).symm.optionCongr

def paleyBit (j : ℕ) (x y : Fin (3^(2*j+1)+1)) : Bool :=
  computedBit _ (decodeWord _ x) (decodeWord _ y)

theorem paley_hadamard (j : ℕ) :
    Matrix.IsHadamard (fun x y => sign (paleyBit j x y)) := by
  let a := 2*j+1
  let H : Matrix (Option (Word a)) (Option (Word a)) ℤ := fun x y => sign (computedBit a x y)
  have hg : Hᵀ*H=(Fintype.card (Option (Word a)):ℤ) • 1 := by simpa [H,a,sign,word_count] using computed_orthogonal j
  have hh := sign_hadamard H (fun x y => by simp [H,sign]) hg
  exact hh.reindex (decodeWord a).symm (decodeWord a).symm

theorem paley_axes (j : ℕ) (x : Fin (3^(2*j+1)+1)) : paleyBit j 0 x=true ∧ paleyBit j x 0=true := by
  have hz : decodeWord (2*j+1) 0 = none := rfl
  simpa only [paleyBit,hz] using computed_axes (2*j+1) (decodeWord _ x)

/-- Quadratic-character lookup on the fixed prime field of order seventeen. -/
def q17 (x : F17) : ℤ := if x=0 then 0 else if ∃ y : F17,x=y*y then 1 else -1

theorem q17_correct (x : F17) : q17 x = quadraticChar F17 x := by
  by_cases hz : x=0
  · simp [q17,hz]
  by_cases hs : ∃ y : F17,x=y*y
  · simp [q17,hz,hs,(quadraticChar_one_iff_isSquare hz).2 hs]
  · have hc := (quadraticChar_eq_neg_one_iff_not_one hz).2 (hs ∘ (quadraticChar_one_iff_isSquare hz).1)
    simp [q17,hz,hs,hc]

def conf : CIdx → CIdx → ℤ
  | none,none => 0
  | some x,some y => q17 (x-y)
  | _,_ => 1

theorem conf_eq (x y) : conf x y=conference x y := by
  cases x <;> cases y <;> first | exact q17_correct _ | rfl

def block36 : CIdx ⊕ CIdx → CIdx ⊕ CIdx → ℤ
  | .inl i,.inl j => conf i j + (if i=j then 1 else 0)
  | .inr i,.inr j => -conf i j - (if i=j then 1 else 0)
  | .inl i,.inr j | .inr i,.inl j => conf i j - (if i=j then 1 else 0)

theorem block36_eq (x y) : block36 x y=table36 x y := by
  cases x <;> cases y <;> simp [block36,table36,conf_eq,Matrix.one_apply]

def decode36 : Fin 36 ≃ (CIdx ⊕ CIdx) :=
  finSumFinEquiv.symm.trans ((finSuccEquiv 17).sumCongr (finSuccEquiv 17))

def raw36 (x y : Fin 36) : ℤ := block36 (decode36 x) (decode36 y)
def norm36 (x y : Fin 36) : ℤ := raw36 x 0 * raw36 0 0 * raw36 0 y * raw36 x y
def confBit (x y : Fin 36) : Bool := decide (norm36 x y=1)

theorem raw36_sign (x y) : raw36 x y=1 ∨ raw36 x y= -1 := by
  simp only [raw36,block36_eq]; exact table36_sign _ _

theorem norm36_sign (x y) : norm36 x y=1 ∨ norm36 x y= -1 := by
  unfold norm36
  rcases raw36_sign x 0 with h|h <;> rcases raw36_sign 0 0 with h'|h' <;>
    rcases raw36_sign 0 y with u|u <;> rcases raw36_sign x y with v|v <;> simp [h,h',u,v]

theorem confBit_eq (x y) : sign (confBit x y)=norm36 x y := by
  rcases norm36_sign x y with h|h <;> simp [confBit,sign,h]

theorem conf_axes (x : Fin 36) : confBit 0 x=true ∧ confBit x 0=true := by
  rcases raw36_sign x 0 with h|h <;> rcases raw36_sign 0 0 with u|u <;>
    rcases raw36_sign 0 x with v|v <;> simp [confBit,norm36,h,u,v]

theorem conf_hadamard : Matrix.IsHadamard (fun x y => sign (confBit x y)) := by
  let R : Matrix (Fin 36) (Fin 36) ℤ := raw36
  have he : R=table36.submatrix decode36 decode36 := by ext i j; exact block36_eq _ _
  have hg : Rᵀ*R=(36:ℤ) • 1 := by
    rw [he,transpose_submatrix,submatrix_mul_equiv,table36_orthogonal]
    change (36:ℤ) • (1 : Matrix _ _ ℤ).submatrix decode36 decode36=_
    rw [submatrix_one_equiv]
  have sq (i j) : raw36 i j * raw36 i j=1 := by rcases raw36_sign i j with h|h <;> simp [h]
  apply sign_hadamard _ (fun i j => by simpa only [confBit_eq] using norm36_sign i j)
  ext i j
  have hi (t : Fin 36) : norm36 t i*norm36 t j=(raw36 0 i*raw36 0 j)*(R t i*R t j) := by
    calc
      _ = ((raw36 t 0*raw36 t 0)*(raw36 0 0*raw36 0 0))*((raw36 0 i*raw36 0 j)*(R t i*R t j)) := by unfold norm36 R; ring
      _ = _ := by rw [sq,sq,one_mul,one_mul]
  change (∑ t, sign (confBit t i)*sign (confBit t j)) = _
  simp only [confBit_eq,hi,←Finset.mul_sum]
  change _*(Rᵀ*R) i j=_
  rw [hg]
  by_cases h : i=j <;> simp [h,sq]

end Patience.Orders.Query
