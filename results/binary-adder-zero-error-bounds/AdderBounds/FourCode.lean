module

public import AdderBounds.FourInputs
public import AdderBounds.Product
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Independent binary books of length 404 and their exact size -/
noncomputable section
namespace AdderBounds.Four

def four {P : Fin 4 → Sort*} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    (i : Fin 4) → P i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

def LabelAt := four (P:=fun _ => Type) LA LB LC Bits
instance labels (i : Fin 4) : Fintype (LabelAt i) :=
  four (P:=fun j => Fintype (LabelAt j)) (inferInstanceAs (Fintype LA))
    (inferInstanceAs (Fintype LB)) (inferInstanceAs (Fintype LC)) (inferInstanceAs (Fintype Bits)) i

def flatten (x : E → Word 4 Bit) : Word 404 Bit := fun j =>
  let ij : E × Fin 4 := finProdFinEquiv.symm j
  x ij.1 ij.2

def send : (i : Fin 4) → LabelAt i → Word 404 Bit :=
  four (P:=fun i => LabelAt i → Word 404 Bit)
    (fun x => flatten (aWord ∘ aSymbol x))
    (fun x => flatten (bWord ∘ marked x))
    (fun x => flatten (cWord ∘ marked x))
    (fun x => flatten (dWord ∘ x))
def code : Books 4 404 := images send
def size := 2^404 * weight widths * weight (band 42 59) * weight (band 44 57)

private def unpack (z : (i : Fin 4) → LabelAt i) : All := (z 0, z 1, z 2, z 3)

private lemma unfold_output (z : (i : Fin 4) → LabelAt i) (e : E) (i : Fin 4) :
    encoded send z (finProdFinEquiv (e,i)) = out (letters (unpack z) e) i := by
  unfold encoded
  rw [Fin.sum_univ_four]
  change (flatten (aWord ∘ aSymbol (z 0)) (finProdFinEquiv (e,i))).val +
      (flatten (bWord ∘ marked (z 1)) (finProdFinEquiv (e,i))).val +
      (flatten (cWord ∘ marked (z 2)) (finProdFinEquiv (e,i))).val +
      (flatten (dWord ∘ (z 3)) (finProdFinEquiv (e,i))).val = _
  simp only [flatten, Equiv.symm_apply_apply]
  rfl

theorem encode_injective : Function.Injective (encoded send) := by
  intro x y h
  have hu : unpack x = unpack y := by
    apply joint_unique
    funext e i
    change out (letters (unpack x) e) i = out (letters (unpack y) e) i
    rw [← unfold_output, ← unfold_output, h]
  funext j
  fin_cases j
  · exact congrArg Prod.fst hu
  · exact congrArg (fun p : All => p.2.1) hu
  · exact congrArg (fun p : All => p.2.2.1) hu
  · exact congrArg (fun p : All => p.2.2.2) hu

private theorem combine (a b c : ℕ) :
    a*2^101 * (b*2^101) * (c*2^101) * 2^101 = 2^404 * a * b * c := by
  rw [show (2:ℕ)^404 = 2^101 * 2^101 * 2^101 * 2^101 by decide +kernel]
  ac_rfl

private theorem collect (v : Fin 4 → ℕ) (a b c s : ℕ)
    (h0 : v 0 = a * 2^101) (h1 : v 1 = b * 2^101) (h2 : v 2 = c * 2^101)
    (h3 : v 3 = 2^101) (hs : s = 2^404 * a * b * c) : (∏ i, v i) = s := by
  rw [Fin.prod_univ_four, h0, h1, h2, h3, hs, combine]

theorem card_product : (∏ i, Fintype.card (LabelAt i)) = size := by
  have transfer (j : Fin 4) (T : Type) [Fintype T] (he : LabelAt j = T) :
      Fintype.card (LabelAt j) = Fintype.card T :=
    Fintype.card_congr (Equiv.cast he)
  have h : Fintype.card Bits = 2^101 := by simp [Bits, Bit, E]
  exact collect (fun i => Fintype.card (LabelAt i)) (weight widths) (weight (band 42 59))
    (weight (band 44 57)) size
    ((transfer 0 LA rfl).trans (card_label widths))
    ((transfer 1 LB rfl).trans (card_label (band 42 59)))
    ((transfer 2 LC rfl).trans (card_label (band 44 57)))
    ((transfer 3 Bits rfl).trans h) rfl

private def accum (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accum m i + Nat.fast_choose 101 i * m i

private lemma accum_correct (m : ℕ → ℕ) (j : ℕ) :
    accum m j = ∑ i ∈ Finset.range j, Nat.choose 101 i * m i := by
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    rw [accum, Finset.sum_range_succ, ih, Nat.choose_eq_fast_choose]

private lemma compute_weight (m : ℕ → ℕ) : weight m = accum m 102 :=
  (accum_correct m 102).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weights :
    weight widths = 4863621346622142342886821418176 ∧
    weight (band 42 59) = 2350840273578252898498781009952 ∧
    weight (band 44 57) = 2121339091874889209841368413152 := by
  rw [compute_weight, compute_weight, compute_weight]
  decide +kernel

theorem size_pos : 0 < size := by
  rw [size, weights.1, weights.2.1, weights.2.2]
  decide +kernel

/-- Equation (16) is the size of a genuine zero-error four-sender code. -/
theorem valid : ZeroError code ∧ Fintype.card (Message code) = size := by
  have hne : Nonempty (∀ j, LabelAt j) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_pi, card_product]
    exact size_pos)
  obtain ⟨he, hc⟩ := encoded_product send hne encode_injective
  exact ⟨he, hc.trans card_product⟩

end AdderBounds.Four
