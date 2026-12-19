module

public import AdderBounds.Mixture

@[expose] public section
/-! # Actual score fibres from independent letters
For a centered score, the acceptance test below sees only the fixed zero
target. The auxiliary thinning mask plays no part in the decoder.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {V E L : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

def bitZ (b : Bool) : ℤ := if b then 1 else 0
def single : Option Bool → ℤ
  | none => 0
  | some b => bitZ b
def centered : Option (Bool × Bool) → ℤ
  | none => 0
  | some (b,c) => bitZ b + bitZ c - 1

def scoreImage (d : E → Edge V) (x : E → ℤ) (v : V) := ∑ e, x e * column (d e) v

def observed {B : Type} (x : E → Option B) := univ.filter fun e => (x e).isSome

def doubled (d : E → Edge V) (e : E × Bool) := d e.1
def twice (I : Finset E) := I ×ˢ (univ : Finset Bool)
def unpack (u : E → Bool × Bool) (e : E × Bool) :=
  if e.2 then (u e.1).1 else (u e.1).2


omit [Fintype E] [DecidableEq E] in
theorem twice_degree (d : E → Edge V) (I : Finset E) (v : V) :
    (incident (doubled d) (twice I) v).card = 2 * (incident d I v).card := by
  have h : incident (doubled d) (twice I) v = twice (incident d I v) := by
    ext e
    exact ⟨fun he => mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp he).1).1,
      (mem_filter.mp he).2⟩, mem_univ _⟩,
      fun he => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_product.mp he).1).1,
      mem_univ _⟩, (mem_filter.mp (mem_product.mp he).1).2⟩⟩
  rw [h]
  simp [twice, mul_comm]

private lemma local_centered (b c : Bool) (a : ℤ) :
    signs b * a + signs c * a = 2 * (centered (some (b,c)) * a) := by
  cases b <;> cases c <;> simp [signs, centered, bitZ] <;> ring

theorem twice_net (d : E → Edge V) (I : Finset E) (u : E → Bool × Bool) (v : V) :
    net (doubled d) (twice I) (unpack u) v =
      2 * scoreImage d (centered ∘ mixture I u) v := by
  unfold net twice scoreImage
  rw [sum_product, mul_sum]
  refine Eq.trans ?_ (sum_subset (subset_univ I) ?_)
  · refine sum_congr rfl fun e he => ?_
    rw [Fintype.sum_bool]
    simp [unpack, doubled, mixture, he]
    exact local_centered _ _ _
  · intro e _ he
    simp [mixture, he, centered]

private lemma single_image (d : E → Edge V) (I : Finset E) (x : E → Bool) :
    scoreImage d (single ∘ mixture I x) = imageBits d I x := by
  funext v
  unfold scoreImage imageBits
  symm
  refine Eq.trans ?_ (sum_subset (subset_univ I) ?_)
  · refine sum_congr rfl fun e he => ?_
    cases hx : x e <;> simp [mixture, he, single, bitZ, hx]
  · intro e _ he
    simp [mixture, he, single]

private lemma observed_mixture {B : Type} (I : Finset E) (u : E → B) :
    observed (mixture I u) = I := by
  ext e
  by_cases he : e ∈ I <;> simp [observed, mixture, he]

private def unpackEquiv (E : Type) : (E → Bool × Bool) ≃ (E × Bool → Bool) where
  toFun := unpack
  invFun x e := (x (e,true), x (e,false))
  left_inv u := by funext e; simp [unpack]
  right_inv x := by funext ⟨e,b⟩; cases b <;> simp [unpack]

variable [Fintype V]

private lemma doubled_retain (d : E → Edge V) (I : Finset E) :
    (∏ v, factor d 2 v I) ≤
      avg (fun u => if scoreImage d (centered ∘ mixture I u) = 0 then 1 else 0) := by
  obtain ⟨z, hz, hp⟩ := large_net (doubled d) (twice I)
  have h0 (v : V) : z v = 0 := by simpa [balance, twice_degree] using hz v
  unfold retention fibreProb avg at hp
  simp_rw [twice_degree] at hp
  rw [← Equiv.sum_comp (unpackEquiv E), ← Fintype.card_congr (unpackEquiv E)] at hp
  refine hp.trans (avg_mono fun u => ?_)
  split
  · rename_i he
    have h : scoreImage d (centered ∘ mixture I u) = 0 := by
      funext v
      have hh : net (doubled d) (twice I) (unpack u) v = z v := congrFun he v
      rw [twice_net, h0] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [h]
  · split <;> norm_num

variable [Fintype L]

theorem visible_fibre (d : E → Edge V) (s : L → Option Bool) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hs : HasMixture s β) (k : ℕ)
    (hr : ∀ v, (incident d univ v).card = k) :
    ∃ z : Finset E → V → ℤ, Q k β 1 ^ Fintype.card V ≤
      avg (fun y => if scoreImage d (single ∘ s ∘ y) = z (observed (s ∘ y)) then 1 else 0) := by
  choose z hz using large_image d
  let test (x : E → Option Bool) : ℝ :=
    if scoreImage d (single ∘ x) = z (observed x) then 1 else 0
  refine ⟨z, ?_⟩
  change _ ≤ avg (fun y => test (s ∘ y))
  rw [mixture_test s hs test]
  refine (retention_power d hβ hβ' 1 k hr).trans (sum_le_sum fun I _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (thin_nonneg hβ hβ' I)
  have h : (∏ v, factor d 1 v I) = retention d I := by simp [retention, factor]
  rw [h]
  refine (hz I).trans (avg_mono fun u => ?_)
  unfold test
  rw [observed_mixture, single_image]
  split <;> simp_all

theorem centered_fibre (d : E → Edge V) (s : L → Option (Bool × Bool)) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hs : HasMixture s β) (k : ℕ)
    (hr : ∀ v, (incident d univ v).card = k) :
    Q k β 2 ^ Fintype.card V ≤
      avg (fun y => if scoreImage d (centered ∘ s ∘ y) = 0 then 1 else 0) := by
  let test (x : E → Option (Bool × Bool)) : ℝ :=
    if scoreImage d (centered ∘ x) = 0 then 1 else 0
  change _ ≤ avg (fun y => test (s ∘ y))
  rw [mixture_test s hs test]
  exact (retention_power d hβ hβ' 2 k hr).trans (sum_le_sum fun I _ =>
    mul_le_mul_of_nonneg_left (doubled_retain d I) (thin_nonneg hβ hβ' I))

end AdderBounds.Graph
