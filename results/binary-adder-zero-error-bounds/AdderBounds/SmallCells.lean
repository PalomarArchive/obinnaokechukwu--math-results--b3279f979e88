module

public import AdderBounds.Histogram
public import AdderBounds.SixBit
public import AdderBounds.Digits

@[expose] public section

/-! # The two- through five-sender columns of Table 2
A switched tuple contributes a doubleton exactly when its unflagged
candidate is legal and reproduces the same received word. The same
check applies to each unshifted digit in the seven-sender product.
-/
noncomputable section
open Finset AdderBounds.Graph AdderBounds.Graph.Config
namespace AdderBounds.Hist
variable {A B C Y : Type} [DecidableEq A] [Fintype A] [Fintype B] [Fintype C]
def legal (T : Switch A B C Y) :=
  univ.filter fun x : LocalTuple A B C => x.2.1=true → x.1 ∈ T.active
def valid4 := (univ : Finset Four.X)
abbrev D := LocalTuple (Fin 4) Bool (Aux 3)
def offset (x : D) := x.2.2.2.2.2.2
def plain := (legal digit).filter fun x => offset x=0

variable {X : Type} [DecidableEq Y]

private theorem trial {s : Finset X} {f : X → Y} {a b : ℕ}
    (k : X → Bool) (qual : X → Prop) [DecidablePred qual] (inv : Y → Bool → X)
    (hs : ∀ x, x ∈ s ↔ qual x)
    (hr : ∀ x, qual x → inv (f x) (k x)=x)
    (hn : s.card = a + 2*b)
    (hc : (s.filter fun x => k x=true ∧
      (let z := inv (f x) false; qual z ∧ k z=false ∧ f z=f x)).card=b) :
    profile s f a b 0 0 := by
  refine paired k (fun x => let z := inv (f x) false; qual z ∧ k z=false ∧ f z=f x) ?_ ?_ hn hc
  · intro x hx y hy e h
    exact (hr x ((hs x).mp hx)).symm.trans (by rw [e,h]; exact hr y ((hs y).mp hy))
  · intro x _ _
    constructor
    · rintro ⟨hz,hk,he⟩; exact ⟨_,(hs _).mpr hz,hk,he⟩
    · rintro ⟨y,hy,hk,he⟩
      have e := hr y ((hs y).mp hy)
      rw [he,hk] at e
      dsimp only
      rw [e]
      exact ⟨(hs _).mp hy,hk,he⟩

private theorem local_trial (T : Switch A B C Y) {a b : ℕ}
    (inv : Y → Bool → LocalTuple A B C)
    (hr : ∀ x : LocalTuple A B C, (x.2.1=true → x.1 ∈ T.active) →
       inv (T.out x) x.2.1=x)
    (hn : (legal T).card = a + 2*b)
    (hc : ((legal T).filter fun x => x.2.1=true ∧
      (let z := inv (T.out x) false; (z.2.1=true → z.1 ∈ T.active) ∧
        z.2.1=false ∧ T.out z=T.out x)).card=b) :
    profile (legal T) T.out a b 0 0 :=
  trial (fun x => x.2.1) (fun x => x.2.1=true → x.1 ∈ T.active) inv
    (by simp [legal]) hr hn hc

set_option synthInstance.maxSize 4096
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem two_cells : counts (legal two) two.out 262 13 0 0 288 := by
  apply cells _ (by decide)
  apply local_trial two recover2 <;> decide +kernel

theorem three_cells : counts (legal three) three.out 744 48 0 0 840 := by
  apply cells _ (by decide)
  apply local_trial three recover3 <;> decide +kernel

theorem four_cells : counts valid4 Four.out 118 37 0 0 192 := by
  apply cells _ (by decide)
  apply trial (fun x => decide (Four.flag x=1)) (fun _ => True) Four.recover4
    (by simp [valid4]) <;> decide +kernel

theorem five_cells : counts (legal five) five.out 228 14 0 0 256 := by
  apply cells _ (by decide)
  apply local_trial five recover5 <;> decide +kernel

theorem low_digit : profile plain digit.out 128 16 0 0 := by
  apply trial (fun x => x.2.1) (fun x => (x.2.1=true → x.1 ∈ digit.active) ∧ offset x=0)
    recover7 (by simp [plain,legal]) <;> decide +kernel

theorem shift_pair : profile (legal shared) shared.out 6 1 0 0 := by
  refine paired (fun x => x.2.1)
    (fun x => ∃ y ∈ legal shared, y.2.1=false ∧ shared.out y=shared.out x)
    (fun x hx y hy e k => (shared_valid x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 e).2 k)
    (fun _ _ _ => Iff.rfl) (by decide +kernel) (by decide +kernel)

theorem read_shift : ∃ r : Word 4 ℕ → Fin 3, ∀ x ∈ legal digit, r (digit.out x) = offset x := by
  refine ⟨fun y => offset (if digit.out (recover7 y false) = y then recover7 y false
    else recover7 y true), ?_⟩
  simp only [legal,mem_filter,mem_univ,true_and]
  decide +kernel
end AdderBounds.Hist
