module

public import AdderBounds.ScoreBooks
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-! # One representative per binary incidence image -/
noncomputable section
open Finset
open scoped Classical
namespace AdderBounds.Graph
variable {V E A : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [DecidableEq A]

def pick (d : E → Edge V) (I : Finset E) (z : V → ℤ) : Finset E :=
  if h : z ∈ imageSet d I then Classical.choose (mem_image.mp h) else ∅

abbrev FlagBook (d : E → Edge V) (U : Finset A) :=
  Σ x : E → A, ↥(imageSet d (mask U x))

def flags {d : E → Edge V} {U : Finset A} (x : FlagBook d U) (e : E) : Bool :=
  decide (e ∈ pick d (mask U x.1) x.2.val)


variable {d : E → Edge V} {U : Finset A}
omit [Fintype E] [DecidableEq E] in
lemma pick_spec {I : Finset E} {z : V → ℤ} (hz : z ∈ imageSet d I) :
    pick d I z ⊆ I ∧ ∑ e ∈ pick d I z, column (d e) = z := by
  have h := Classical.choose_spec (mem_image.mp hz)
  unfold pick
  rw [dite_eq_left hz]
  exact ⟨mem_powerset.mp h.1, h.2⟩

theorem flag_active (x : FlagBook d U) (e : E) (he : flags x e = true) : x.1 e ∈ U :=
  (mem_filter.mp ((pick_spec x.2.property).1 (of_decide_eq_true he))).2

theorem flag_image (x : FlagBook d U) : scoreImage d (bitZ ∘ flags x) = x.2.val := by
  funext v
  have h := congrFun (pick_spec x.2.property).2 v
  rw [Finset.sum_apply] at h
  unfold scoreImage flags bitZ
  simpa [ite_mul] using h

theorem same_flags {x y : FlagBook d U} (ha : mask U x.1 = mask U y.1)
    (hi : scoreImage d (bitZ ∘ flags x) = scoreImage d (bitZ ∘ flags y)) :
    flags x = flags y := by
  rw [flag_image, flag_image] at hi
  funext e
  unfold flags
  rw [hi, ha]

theorem flag_ext {x y : FlagBook d U} (ha : x.1 = y.1) (hf : flags x = flags y) :
    x = y := by
  have he : x.2.val = y.2.val := by rw [← flag_image, ← flag_image, hf]
  rcases x with ⟨a,b⟩
  rcases y with ⟨a',b'⟩
  change a = a' at ha
  subst a'
  exact congrArg (Sigma.mk a) (Subtype.ext he)

theorem flag_ratio [Fintype A] (d : E → Edge V) (U : Finset A) :
    (Fintype.card (FlagBook d U) : ℝ) / Fintype.card A ^ Fintype.card E =
    avg (fun x => ((imageSet d (mask U x)).card : ℝ)) := by
  simp [FlagBook, Fintype.card_sigma, avg]

theorem flag_size [Fintype A] [Nonempty A] (d : E → Edge V) (U : Finset A) :
    (∑ F ∈ forests d univ, fraction U ^ F.card) ≤
    (Fintype.card (FlagBook d U) : ℝ) / Fintype.card A ^ Fintype.card E := by
  rw [flag_ratio]
  exact expected_image d U

end AdderBounds.Graph
