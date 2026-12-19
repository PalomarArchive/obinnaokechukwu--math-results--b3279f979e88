module

public import AdderBounds.Repeat

@[expose] public section

/-! # Parity joining of arbitrary equal-length zero-error books -/


noncomputable section
open Finset
namespace AdderBounds.Recursive
open Graph.Config
variable {n a b : ℕ} (A : Books a n) (B : Books b n)

def second (y : Fin 2) (i : Fin 2) := if i=0 then y else 1-y
def extra (z : Word n (Fin 2)) (i : Fin 2) : Word n (Fin 2) := if i=0 then z else fun _ => 0
def blocks (x : Message A × Message B) (i : Fin 2) (j : Fin n) :=
  output A x.1 j + ∑ r, (second ((x.2 r).val j) i).val
def joined (x : Word n (Fin 2) × Message A × Message B) (i : Fin 2) (j : Fin n) :=
  (extra x.1 i j).val + blocks A B x.2 i j

theorem independent : Emits (a+b+1) (joined A B) := by
  suffices h : Emits (a+b) (blocks A B) from h.cons extra
  let send : Fin (a+b) → Message A × Message B → Fin 2 → Word n (Fin 2) :=
    Fin.append (fun k x _ => (x.1 k).val) (fun k x i j => second ((x.2 k).val j) i)
  refine ⟨send,?_,?_⟩
  · intro x i j
    simp only [blocks,output,Fin.sum_univ_add,send,Fin.append,Fin.addCases_left,Fin.addCases_right]
  · intro v
    refine ⟨(fun k => (v (Fin.castAdd b k)).1 k, fun r => (v (Fin.natAdd a r)).2 r),?_⟩
    intro j
    cases j using Fin.addCases <;> simp only [send,Fin.append,Fin.addCases_left,Fin.addCases_right]

theorem sum_pair (x : Word n (Fin 2) × Message A × Message B) (i : Fin n) :
    joined A B x 0 i + joined A B x 1 i = (x.1 i).val + 2*output A x.2.1 i + b := by
  have h : ∀ y : Fin 2, y.val+(1-y).val=1 := by decide
  have hs : ∑ r, ((x.2.2 r).val i).val + ∑ r, (1-(x.2.2 r).val i).val = b := by
    simp [←sum_add_distrib,h]
  norm_num [joined,blocks,second,extra]
  omega

theorem recover (hA : ZeroError A) (hB : ZeroError B) : Function.Injective (joined A B) := by
  rintro ⟨z,x,y⟩ ⟨w,X,Y⟩ e
  have h (j : Fin n) := (sum_pair A B (z,x,y) j).symm.trans
    ((congrArg (fun f => f 0 j + f 1 j) e).trans (sum_pair A B (w,X,Y) j))
  simp only at h
  have hz : z=w := by
    funext j
    have h' := h j
    exact Fin.ext (by omega)
  subst w
  have hx : x=X := hA.2 (funext fun j => by have := h j; omega)
  subst X
  have hy : y=Y := by
    apply hB.2
    funext j
    have h' := congrFun (congrFun e 0) j
    simpa [joined,blocks,output,extra,second] using h'
  rw [hy]

theorem combine (hn : 0 < n) (A : Books a n) (B : Books b n)
    (hA : ZeroError A) (hB : ZeroError B) :
    ∃ C : Books (a+b+1) (2*n), ZeroError C ∧ rate C = (1+rate A+rate B)/2 := by
  have hm : Fintype.card (Word n (Fin 2) × Message A × Message B) =
      2^n*(Fintype.card (Message A)*Fintype.card (Message B)) := by
    rw [Fintype.card_prod,Fintype.card_prod,show Fintype.card (Word n (Fin 2)) = 2^n by simp [Word]]
  have ha := message_pos hA
  have hb := message_pos hB
  have hc := (independent A B).books (by rw [hm];positivity) (recover A B hA hB)
  rw [Fintype.card_fin,hm] at hc
  obtain ⟨C,hC,he⟩ := hc
  refine ⟨C,hC,?_⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [rate_eq_log_card hC,rate_eq_log_card hA,rate_eq_log_card hB,he,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
    show Real.logb 2 2 = 1 by rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']]
  field_simp
  ring

end AdderBounds.Recursive
