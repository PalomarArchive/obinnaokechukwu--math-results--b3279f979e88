module

public import AdderBounds.SmallCells
public import AdderBounds.DualCells

@[expose] public section

/-! # The complete seven-sender histogram, and all of Table 2
The shared shift need not have independent coordinates. Recover it, then
subtract it to factor the collision relation on the eight-bit output.
-/
noncomputable section
open Finset AdderBounds.Graph AdderBounds.Graph.Config
namespace AdderBounds.Hist
abbrev CShift := LocalTuple (Fin 3) Bool Unit
def states := plain ×ˢ plain ×ˢ legal shared
def insertShift (x : D) (z : Fin 3) : D :=
  let a := x.2.2.2
  (x.1,x.2.1,x.2.2.1,a.1,a.2.1,a.2.2.1,z)
def full (x : D × D × CShift) : Word 8 ℕ :=
  let z := shared.out x.2.2
  Fin.append (digit.out (insertShift x.1 z.1)) (digit.out (insertShift x.2.1 z.2))

set_option maxRecDepth 16384
private lemma legal_offset {x : D} (hx : x ∈ plain) (a : Fin 3) :
    insertShift x a ∈ legal digit := by
  have ex := (mem_filter.mp hx).1
  simp only [legal,mem_filter,mem_univ,true_and] at ex ⊢
  exact ex

private lemma shifted {x : D} (hx : x ∈ plain) (a : Fin 3) (i : Fin 4) :
    digit.out (insertShift x a) i = digit.out x i + a.val := by
  have hz := (mem_filter.mp hx).2
  unfold offset at hz
  simp only [digit,insertShift,hz,Fin.val_zero]
  omega

private lemma recover {x y : D} (hx : x ∈ plain) (hy : y ∈ plain) (a b : Fin 3) :
    digit.out (insertShift x a) = digit.out (insertShift y b) ↔
      digit.out x = digit.out y ∧ a=b := by
  constructor
  · intro e
    obtain ⟨r,hr⟩ := read_shift
    have hab : a=b := (hr _ (legal_offset hx a)).symm.trans
      ((congrArg r e).trans (hr _ (legal_offset hy b)))
    refine ⟨?_,hab⟩
    funext i
    have he := congrFun e i
    rw [shifted hx,shifted hy,hab] at he
    exact Nat.add_right_cancel he
  · rintro ⟨he,rfl⟩
    funext i
    rw [shifted hx,shifted hy,he]

private lemma append4 {p q r s : Word 4 ℕ} :
    Fin.append p q = Fin.append r s ↔ p=r ∧ q=s := by
  constructor
  · intro h
    constructor <;> funext i
    · simpa only [Fin.append,Fin.addCases_left] using congrFun h (Fin.castAdd 4 i)
    · simpa only [Fin.append,Fin.addCases_right] using congrFun h (Fin.natAdd 4 i)
  · rintro ⟨rfl,rfl⟩
    rfl
theorem separation (x : D × D × CShift) (hx : x ∈ states)
    (y : D × D × CShift) (hy : y ∈ states) :
    full x = full y ↔
      Prod.map digit.out (Prod.map digit.out shared.out) x =
      Prod.map digit.out (Prod.map digit.out shared.out) y := by
  simp only [states,mem_product] at hx hy
  simp only [full,append4,recover hx.1 hy.1,recover hx.2.1 hy.2.1,
    Prod.map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨h₁,h₃,Prod.ext h₂ h₄⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,congrArg Prod.fst h₃⟩,h₂,congrArg Prod.snd h₃⟩

theorem seven_cells : counts states full 98304 40960 5632 256 204800 := by
  apply cells _ (by decide)
  intro w
  rw [normalize separation]
  unfold states
  rw [product,low_digit]
  simp only [product,low_digit _,shift_pair _]
  ring
theorem table_two :
    counts (legal two) two.out 262 13 0 0 288 ∧
    counts (legal three) three.out 744 48 0 0 840 ∧
    counts valid4 Four.out 118 37 0 0 192 ∧
    counts (legal five) five.out 228 14 0 0 256 ∧
    counts univ (both out6 0 3) 256 64 0 0 384 ∧
    counts states full 98304 40960 5632 256 204800 ∧
    counts univ (both out8 0 7) 8192 1024 0 0 10240 :=
  ⟨two_cells,three_cells,four_cells,five_cells,six_cells,seven_cells,eight_cells⟩
end AdderBounds.Hist
