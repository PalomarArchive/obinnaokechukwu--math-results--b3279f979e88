module
public import Patience.OrdersOracleBase

/-! # Mixed-radix tensor query
Finite indices are decomposed by quotient and remainder. Each recursive call
reads one factor at the local address and multiplies one bit of sign. -/
@[expose] public section
namespace Patience.Orders.Query
open Matrix
open scoped Kronecker

inductive Factor | two | thirtySix | paley (j : ℕ) deriving DecidableEq,Repr

def size : Factor → ℕ
  | .two => 2 | .thirtySix => 36 | .paley j => 3^(2*j+1)+1

def factorBit : (f : Factor) → Fin (size f) → Fin (size f) → Bool
  | .two,i,j => decide (i.val=0 ∨ j.val=0)
  | .thirtySix,i,j => confBit i j
  | .paley j,x,y => paleyBit j x y

theorem factor_good (f : Factor) : Matrix.IsHadamard (fun i j => sign (factorBit f i j)) := by
  cases f with
  | two =>
    change Matrix.IsHadamard (fun (i j : Fin 2) => sign (decide (i.val=0 ∨ j.val=0)))
    apply sign_hadamard _ (fun i j => by unfold sign; split <;> simp)
    decide
  | thirtySix => exact conf_hadamard
  | paley j => exact paley_hadamard j

theorem size_pos (f : Factor) : 0<size f := by cases f <;> simp [size]

theorem factor_axes (f : Factor) (i j : Fin (size f)) (h : i.val=0 ∨ j.val=0) :
    factorBit f i j=true := by
  cases f with
  | two => simpa only [factorBit,decide_eq_true_eq] using h
  | thirtySix =>
    change Fin 36 at i j
    change confBit i j=true
    rcases h with hi|hj
    · have he : (i : Fin 36)=0 := Fin.ext hi
      rw [he]; exact (conf_axes j).1
    · have he : (j : Fin 36)=0 := Fin.ext hj
      rw [he]; exact (conf_axes i).2
  | paley t =>
    change Fin (3^(2*t+1)+1) at i j
    change paleyBit t i j=true
    rcases h with hi|hj
    · have he : (i : Fin (3^(2*t+1)+1))=0 := Fin.ext hi
      rw [he]; exact (paley_axes t j).1
    · have he : (j : Fin (3^(2*t+1)+1))=0 := Fin.ext hj
      rw [he]; exact (paley_axes t i).2

def width : List Factor → ℕ
  | [] => 1
  | f::fs => size f*width fs

theorem width_pos (fs : List Factor) : 0<width fs := by
  induction fs with
  | nil => decide
  | cons f fs ih => exact Nat.mul_pos (size_pos f) ih

def tensor : (fs : List Factor) → Fin (width fs) → Fin (width fs) → Bool
  | [],_,_ => true
  | f::fs,i,j =>
    let u := finProdFinEquiv.symm i
    let v := finProdFinEquiv.symm j
    factorBit f u.1 v.1 == tensor fs u.2 v.2

theorem sign_beq (a b : Bool) : sign (a==b) = sign a*sign b := by cases a <;> cases b <;> decide

theorem tensor_good (fs : List Factor) : Matrix.IsHadamard (fun i j => sign (tensor fs i j)) := by
  induction fs with
  | nil =>
    change Matrix.IsHadamard (fun (_ _ : Fin 1) => (1:ℤ))
    apply sign_hadamard _ (fun _ _ => Or.inl rfl)
    decide
  | cons f fs ih =>
    let e := finProdFinEquiv (m:=size f) (n:=width fs)
    let H : Matrix (Fin (size f)) (Fin (size f)) ℤ := fun i j => sign (factorBit f i j)
    let G : Matrix (Fin (width fs)) (Fin (width fs)) ℤ := fun i j => sign (tensor fs i j)
    have he : (fun i j => sign (tensor (f::fs) i j)) = (H ⊗ₖ G).reindex e e := by
      ext i j; exact sign_beq _ _
    rw [he]
    exact ((factor_good f).kronecker ih).reindex e e

theorem tensor_axes (fs : List Factor) (i j : Fin (width fs)) (h : i.val=0 ∨ j.val=0) :
    tensor fs i j=true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases h with hi|hj
    · have hu : (finProdFinEquiv (m:=size f) (n:=width fs)).symm i |>.1.val = 0 := by
        change i.val/width fs=0; simp [hi]
      have hv : (finProdFinEquiv (m:=size f) (n:=width fs)).symm i |>.2.val = 0 := by
        change i.val%width fs=0; simp [hi]
      simp only [tensor,factor_axes _ _ _ (Or.inl hu),ih _ _ (Or.inl hv),beq_self_eq_true]
    · have hu : (finProdFinEquiv (m:=size f) (n:=width fs)).symm j |>.1.val = 0 := by
        change j.val/width fs=0; simp [hj]
      have hv : (finProdFinEquiv (m:=size f) (n:=width fs)).symm j |>.2.val = 0 := by
        change j.val%width fs=0; simp [hj]
      simp only [tensor,factor_axes _ _ _ (Or.inr hu),ih _ _ (Or.inr hv),beq_self_eq_true]

def oracle (fs : List Factor) (i j : ℕ) : Bool :=
  if hi : i < width fs then if hj : j < width fs then tensor fs ⟨i,hi⟩ ⟨j,hj⟩ else true else true

theorem oracle_on (fs : List Factor) (i j : Fin (width fs)) : oracle fs i j = tensor fs i j := by
  simp [oracle,i.isLt,j.isLt]

end Patience.Orders.Query
