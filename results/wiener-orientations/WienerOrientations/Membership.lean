module

public import WienerOrientations.Machine

@[expose] public section

/-! Corollary 6.2: the guessed words run through exactly the typed
certificates, including the sentinel at n and no out-of-range entries. -/
namespace WienerOrientations.Word
open Verification

set_option autoImplicit false
variable {n : ℕ}

private def decode (w : Guess n) : Certificate (Fin n) where
  arcs := w.bit
  color := w.trit
  d x y := Fin.cast (by rw [Fintype.card_fin]) (w.index x y)

private def encode (c : Certificate (Fin n)) : Guess n where
  trit := c.color
  bit := c.arcs
  index x y := Fin.cast (by rw [Fintype.card_fin]) (c.d x y)

private theorem decode_encode (c : Certificate (Fin n)) : decode (encode c) = c := by
  rfl

private theorem extend_input (x : GraphInput) (w : Guess x.n) :
    letI := x.dec
    ((graphTape x).extend w).mem =
      Checker.input x.G (min x.t (x.n^3)) (decode w) := by
  funext b i j
  match b with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem checker_exact (x : GraphInput) (g : ℕ) :
    (∃ w : Guess x.n, ((graphTape x).extend w).read (Checker.program g) = 1) ↔
      (wienerProblem g).yes x := by
  let _ := x.dec
  change _ ↔ x.G.Colorable 3 ∧ (g : ℕ∞) ≤ x.G.egirth ∧ minimum x.G ≤ x.t
  rw [← Checker.recognized_clip x.G x.t g]
  constructor
  · rintro ⟨w, h⟩
    refine ⟨decode w, ?_⟩
    rw [← extend_input x w]
    exact h
  · rintro ⟨c, h⟩
    refine ⟨encode c, ?_⟩
    have he := extend_input x (@encode x.n c)
    rw [decode_encode] at he
    rw [← he] at h
    exact h

private def inputBudget : Budget :=
  .add (.add .size (.mul (.mul .size .size) .size)) (.const 2)

private theorem inputBudget_spec (n : ℕ) : inputBudget.atSize n = n + n^3 + 2 := by
  simp [inputBudget, Budget.atSize, pow_succ]

private theorem guess_fits (x : GraphInput) (w : Guess x.n) :
    Fits ((graphTape x).extend w).mem (fun _ => 0) (inputBudget.atSize x.n) := by
  let _ := x.dec
  rw [extend_input, inputBudget_spec]
  have h := Checker.fits_input x.G (min x.t (x.n^3)) (decode w)
  have ht : x.n + min x.t (x.n^3) + 2 ≤ x.n + x.n^3 + 2 := by omega
  exact ⟨fun i j k => (h.1 i j k).trans ht, fun i => (h.2 i).trans ht⟩

theorem member (g : ℕ) : InNP (wienerProblem g) := by
  apply direct _ (Checker.program g) inputBudget
  · intro x
    change x.n ≤ inputBudget.atSize x.n ∧
      ∀ w : Guess x.n, Fits ((graphTape x).extend w).mem (fun _ => 0) (inputBudget.atSize x.n)
    exact ⟨by rw [inputBudget_spec]; omega, guess_fits x⟩
  · exact fun x => (checker_exact x g).symm

end WienerOrientations.Word
