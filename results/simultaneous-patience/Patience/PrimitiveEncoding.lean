module
public import Patience.PrimitiveElimination
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Binary equations for a signed row (§4) -/

namespace Patience.Primitive

open Matrix

/-- D y + C x = 0 determines the auxiliary variables y = W x.
Only D and C appear in the actual encoding, not the possibly large entries of W. -/
public structure RowEncoding {n : Type} (a : Type) [Fintype a] [DecidableEq a] (w : n → ℤ) where
  D : Matrix a a ℤ
  C : Matrix a n ℤ
  W : Matrix a n ℤ
  output : a
  binaryD : ∀ i j, D i j = 0 ∨ D i j = 1
  binaryC : ∀ i j, C i j = 0 ∨ C i j = 1
  detD : D.det = 1
  equations : D * W = -C
  result : ∀ j, W output j = w j

private def digitD : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 1,1,0,0; 0,1,1,0; 0,0,1,1]

private theorem digitD_det : digitD.det = 1 := by
  have ht : digitD.IsLowerTriangular := by decide
  rw [Matrix.det_of_isLowerTriangular digitD ht]
  simp [Fin.prod_univ_succ, digitD]

private def extendDigit {n a : Type} [Fintype a] [DecidableEq a] {s : n → ℤ}
    (e : RowEncoding a s) (P N : n → ℤ) (hP : ∀ j, P j = 0 ∨ P j = 1)
    (hN : ∀ j, N j = 0 ∨ N j = 1) :
    RowEncoding (a ⊕ Fin 4) (fun j => 2*s j + P j - N j) := by
  let t : a → ℤ := fun i => if i = e.output then 1 else 0
  let F : Matrix (Fin 4) a ℤ := Matrix.of ![t,0,t,0]
  let K : Matrix (Fin 4) n ℤ := Matrix.of ![0,0,P,N]
  let V : Matrix (Fin 4) n ℤ := Matrix.of ![-s,s,-(s+s+P),s+s+P-N]
  refine ⟨fromBlocks e.D 0 F digitD, fromRows e.C K, fromRows e.W V, Sum.inr 3,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j)
    · exact e.binaryD _ _
    · exact Or.inl rfl
    · by_cases he : j = e.output <;> fin_cases i <;> simp [F,t,he]
    · change digitD i j = 0 ∨ digitD i j = 1
      fin_cases i <;> fin_cases j <;> decide
  · rintro (i|i) j
    · exact e.binaryC _ _
    · fin_cases i <;> simp [K,hP j,hN j]
  · rw [Matrix.det_fromBlocks_zero₁₂, e.detD, digitD_det, one_mul]
  · rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_neg, Matrix.zero_mul, add_zero,
      e.equations]
    congr 1
    ext i j
    have ht : (t ᵥ* e.W) j = s j := by simp [t, Matrix.vecMul, dotProduct, ite_mul, e.result]
    fin_cases i <;> simp [F,K,V,digitD,ht] <;> ring
  · intro j; simp [V]; ring

/-- The zeroth gate produces zero without reading an original variable. -/
private def encodeZero {n : Type} : RowEncoding Unit (fun _ : n => 0) where
  D := 1
  C := 0
  W := 0
  output := ()
  binaryD := by intro i j; right; simp
  binaryC := by intros; left; rfl
  detD := Matrix.det_one
  equations := by simp
  result := by intros; rfl

/-- Wire positions: one zero gate, then four gates for each digit. -/
@[expose] public def Wires : ℕ → Type
  | 0 => Unit
  | b+1 => Wires b ⊕ Fin 4

public instance wireFintype : (b : ℕ) → Fintype (Wires b)
  | 0 => inferInstanceAs (Fintype Unit)
  | b+1 => let := wireFintype b; inferInstanceAs (Fintype (Wires b ⊕ Fin 4))

public instance wireDecidableEq : (b : ℕ) → DecidableEq (Wires b)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | b+1 => let := wireDecidableEq b; inferInstanceAs (DecidableEq (Wires b ⊕ Fin 4))

public theorem card_wires (b : ℕ) : Fintype.card (Wires b) = 1+4*b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change Fintype.card (Wires b ⊕ Fin 4) = 1+4*(b+1)
    rw [Fintype.card_sum, ih, Fintype.card_fin]
    omega

private theorem encodeNaturals {n : Type} (b : ℕ) (p m : n → ℕ)
    (hp : ∀ j, p j < 2^b) (hm : ∀ j, m j < 2^b) :
    Nonempty (RowEncoding (Wires b) (fun j => (p j : ℤ) - (m j : ℤ))) := by
  induction b generalizing p m with
  | zero =>
    have hz : (fun j => (p j : ℤ) - (m j : ℤ)) = (fun _ => (0 : ℤ)) := by
      funext j
      have h1 := hp j
      have h2 := hm j
      simp only [pow_zero] at h1 h2
      omega
    rw [hz]
    exact ⟨encodeZero⟩
  | succ b ih =>
    have half (z : ℕ) (hz : z < 2^(b+1)) : z/2 < 2^b := by
      rw [pow_succ] at hz
      omega
    obtain ⟨e⟩ := ih (fun j => p j/2) (fun j => m j/2)
      (fun j => half _ (hp j)) (fun j => half _ (hm j))
    let P (j : n) : ℤ := p j % 2
    let N (j : n) : ℤ := m j % 2
    have bin (z : ℕ) : (↑(z % 2) : ℤ) = 0 ∨ (↑(z % 2) : ℤ) = 1 := by omega
    let e' := extendDigit e P N (fun j => bin (p j)) (fun j => bin (m j))
    have eq : (fun j => 2 * ((↑(p j/2) : ℤ) - ↑(m j/2)) + P j - N j) =
        (fun j => (p j : ℤ) - (m j : ℤ)) := by
      funext j
      dsimp [P,N]
      omega
    rw [← eq]
    exact ⟨e'⟩

/-- Every signed row with entries of magnitude <2^b admits a binary equation system
of exactly 1+4b wires. In particular, the bound does not grow with the row width. -/
public theorem signed_row_encoding {n : Type} (w : n → ℤ) (b : ℕ)
    (hw : ∀ j, (w j).natAbs < 2^b) : Nonempty (RowEncoding (Wires b) w) := by
  have hpos (j : n) : (w j).toNat < 2^b := by have := hw j; omega
  have hneg (j : n) : (-w j).toNat < 2^b := by have := hw j; omega
  have he := encodeNaturals b (fun j => (w j).toNat) (fun j => (-w j).toNat) hpos hneg
  have eq : (fun j => (↑(w j).toNat : ℤ) - ↑(-w j).toNat) = w := by ext j; omega
  rwa [eq] at he

end Patience.Primitive
