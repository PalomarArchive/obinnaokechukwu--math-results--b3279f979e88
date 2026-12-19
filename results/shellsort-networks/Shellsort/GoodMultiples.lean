module

public import Shellsort.CircleWave
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Many useful multiples at a fixed winding (Lemma 4)
Translate the failures back by the first quarter-turn: they land injectively in
the successful multiples. All counts are natural; no conversion to densities is used.
-/

open Finset
namespace Shellsort
variable {q : ℝ} [hq : Fact (0 < q)]

/-- A circle element admits a real lift whose absolute value is precisely its quotient norm. -/
theorem exists_signed_lift (t : AddCircle q) :
    ∃ r : ℝ, (r : AddCircle q) = t ∧ |r| = ‖t‖ := by
  let a := AddCircle.equivIoc q (-(q/2)) t
  let r : ℝ := a
  have hr : (r : AddCircle q) = t := AddCircle.coe_equivIoc
  refine ⟨r, hr, ?_⟩
  rw [← hr]
  symm
  apply (AddCircle.norm_coe_eq_abs_iff q hq.out.ne').2
  rw [abs_of_pos hq.out, abs_le]
  constructor
  · exact a.property.1.le
  · have H := a.property.2; change r ≤ -(q/2)+q at H; linarith

/-- No aliasing occurs before a multiple of a shortest lift exceeds a half-turn. -/
theorem norm_nsmul_of_le_half (t : AddCircle q) {k : ℕ} (hk : (k:ℝ)*‖t‖ ≤ q/2) :
    ‖k • t‖ = (k:ℝ)*‖t‖ := by
  obtain ⟨r,hr,hn⟩ := exists_signed_lift t
  have he : ((k:ℝ)*r : AddCircle q) = k • t := by
    rw [← hr, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [← he]
  calc
    ‖(((k:ℝ)*r : ℝ) : AddCircle q)‖ = |(k:ℝ)*r| := by
      apply (AddCircle.norm_coe_eq_abs_iff q hq.out.ne').2
      simpa [abs_mul, hn, abs_of_pos hq.out] using hk
    _ = (k:ℝ)*‖t‖ := by simp [abs_mul, hn]

/-- Integer index of the first shortest-lift multiple reaching a quarter turn. -/
theorem exists_quarter_multiple {d : ℝ} (hd : 0 < d) (hdq : d ≤ q/2) :
    ∃ r : ℕ, 0 < r ∧ q/4 ≤ (r:ℝ)*d ∧ (r:ℝ)*d ≤ q/2 := by
  by_cases h : q/4 ≤ d
  · exact ⟨1, by decide, by simpa, by simpa⟩
  · let r := ⌈q/(4*d)⌉₊
    have hd4 : 0 < 4*d := by positivity
    have hpos : 0 < q/(4*d) := div_pos hq.out hd4
    refine ⟨r, Nat.one_le_ceil_iff.mpr hpos, ?_, ?_⟩
    · have H := (div_le_iff₀ hd4).1 (Nat.le_ceil (q/(4*d)))
      dsimp [r]; nlinarith
    · have H := (Nat.ceil_lt_add_one hpos.le)
      change (r:ℝ) < q/(4*d)+1 at H
      have H' : (r:ℝ)-1 < q/(4*d) := by linarith
      have H'' := (lt_div_iff₀ hd4).1 H'
      nlinarith

noncomputable def goodMultiples (t : AddCircle q) (h : ℝ) (K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 K).filter fun (k : ℕ) => (k:ℝ)*h ≤ ‖k • t‖

/-- The good multiples have at least half the mass of [1,K]; for K=1, h≤‖t‖
alone is enough, with no q/8 requirement. -/
theorem half_good (t : AddCircle q) {h : ℝ} (hh : 0 < h) (ht : h ≤ ‖t‖)
    (K : ℕ) (hK : K = 1 ∨ (K:ℝ)*h ≤ q/8) :
    K ≤ 2 * (goodMultiples t h K).card := by
  classical
  let G := goodMultiples t h K
  let B := (Icc 1 K).filter fun (k : ℕ) => ¬(k:ℝ)*h ≤ ‖k • t‖
  have hsplit : G.card+B.card = K := by
    simpa [G,B,goodMultiples, Nat.card_Icc] using
      (Finset.card_filter_add_card_filter_not (s:=Icc 1 K) (p:=fun (k : ℕ) => (k:ℝ)*h ≤ ‖k • t‖))
  obtain ⟨r,hrpos,hrlo,hrhi⟩ := exists_quarter_multiple (hh.trans_le ht)
    (by simpa [abs_of_pos hq.out] using AddCircle.norm_le_half_period q (x:=t) hq.out.ne')
  have hfail : ∀ k ∈ B, r < k := by
    intro k hk
    simp only [B, Finset.mem_filter, Finset.mem_Icc, not_le] at hk
    by_contra! hkr
    have H : (k:ℝ)*‖t‖ ≤ q/2 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) (norm_nonneg t)).trans hrhi
    have H' := norm_nsmul_of_le_half t H
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)]
  have hig : Set.MapsTo (fun k : ℕ => k-r) B G := by
    intro k hk
    have hrk := hfail k hk
    change k ∈ B at hk
    simp only [B, Finset.mem_filter, Finset.mem_Icc, not_le] at hk
    change k-r ∈ G
    simp only [G, goodMultiples, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_contra! hbad
    have hkK : (k:ℝ) ≤ K := by exact_mod_cast hk.1.2
    have positiveK : K ≠ 1 := by omega
    have hk8 := hK.resolve_left positiveK
    have he : r • t = k • t - (k-r) • t := by
      rw [eq_sub_iff_add_eq, ← add_nsmul]; congr 1; omega
    have hlo : q/4 ≤ ‖r • t‖ := by rw [norm_nsmul_of_le_half t hrhi]; exact hrlo
    have hu : ‖r • t‖ ≤ ‖k • t‖ + ‖(k-r) • t‖ := he ▸ norm_sub_le _ _
    rw [Nat.cast_sub hrk.le] at hbad
    nlinarith [mul_le_mul_of_nonneg_right hkK hh.le, mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ)) hh.le]
  have hle : B.card ≤ G.card := Finset.card_le_card_of_injOn _ hig (by
    intro k hk l hl he
    have H := hfail k hk; have H' := hfail l hl; dsimp at he; omega)
  change K ≤ 2 * G.card
  omega

end Shellsort
