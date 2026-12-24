module
public import Patience.UpperFairSplit
public import Patience.UpperFairPadding
public import Patience.TourLowerExtrema

/-! # The fair finite lower estimate on actual game extrema -/
open Patience.Tour
open scoped ENNReal
namespace Patience.Fair

public theorem fair_split_lower {r q n : ℕ} [NeZero n] (hr : 4≤r)
    (hav : Orders.Available r) (hq : 0<q) (hfit : r^2+3≤n) :
    let b := (q:ℝ)*r
    let s := r*(r-1)
    b^(s/2-1) ≤ (F q n).toReal ∧ b^(s/2-1) ≤ (R q n).toReal := by
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨H,hg,hc,_,hs⟩ := hav.real_table
    have hlen : 2≤length k := by
      rw [length_eq]; exact (by omega : 2≤k).trans (Nat.le_mul_of_pos_left k (Nat.succ_pos k))
    let l : Fin (length k) := ⟨length k/2-1,by omega⟩
    let j : Fin (length k) := ⟨length k/2,by omega⟩
    have hadj : l.val+1=j.val := by dsimp [l,j]; omega
    let S := middleCore H hg hc hs (by omega : 2≤k) hq l j hadj
    let b := (q:ℝ)*((k+1:ℕ):ℝ)
    have hb : 1≤b := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast Nat.succ_pos k)
    obtain ⟨hx,hy⟩ := middle_mass H hg hc hs (by omega : 2≤k) hq l j hadj
    have hcard : Fintype.card (Point k)+3≤n := by simpa [Point,pow_two] using hfit
    have hl : ENNReal.ofReal (b^(length k/2-1)) ≤ F q n ∧
        ENNReal.ofReal (b^(length k/2-1)) ≤ R q n :=
      padded_core_lower hq S hcard _ hx ((pow_le_pow_right₀ hb (by dsimp [j]; omega : length k/2-1≤length k-1-j.val)).trans hy)
    have hh (Z : ℝ≥0∞) (hZ : Z≠⊤) (h : ENNReal.ofReal (b^(length k/2-1))≤Z) :
        b^(length k/2-1)≤Z.toReal := by
      simpa only [ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans hb) _)] using ENNReal.toReal_mono hZ h
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hU := fair_extrema_le_sqrt (n:=m) hq
    have hf : F q n ≠ ⊤ := hm ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU.1
    have hR : R q n ≠ ⊤ := hm ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU.2
    simpa only [Nat.add_one_sub_one,←length_eq] using And.intro (hh _ hf hl.1) (hh _ hR hl.2)

public theorem fair_squared_lower {r q n : ℕ} [NeZero n] (hr : 4≤r)
    (hav : Orders.Available r) (hq : 0<q) (hfit : r^2+3≤n) :
    ((q:ℝ)*r)^(r*(r-1)-3) ≤ (F q n).toReal^2 ∧
    ((q:ℝ)*r)^(r*(r-1)-3) ≤ (R q n).toReal^2 := by
  let b := (q:ℝ)*r
  let s := r*(r-1)
  have hb : 1≤b := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast (by omega : 1≤r))
  have hh (z : ℝ) (hz : b^(s/2-1)≤z) : b^(s-3)≤z^2 := by
    have h := pow_le_pow_right₀ hb (by omega : s-3≤(s/2-1)*2)
    rw [pow_mul] at h
    exact h.trans (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hb) _) hz _)
  obtain ⟨hF,hR⟩ := fair_split_lower hr hav hq hfit
  exact ⟨hh _ hF,hh _ hR⟩
end Patience.Fair
