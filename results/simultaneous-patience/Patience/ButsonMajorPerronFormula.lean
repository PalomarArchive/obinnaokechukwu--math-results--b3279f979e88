module
public import Patience.ButsonMajorPerronScalar

/-! # Actual coarse truncated Perron formula, HT (4.5) -/

@[expose] public section
namespace Patience.Sharp
open Real Finset
noncomputable section

/-- Source scalar cutoff in the truncated Perron remainder. -/
def smoothPerronErrorWeight (T z : ℝ) : ℝ :=
  if z=1 then 1 else min 1 (T*|log z|)⁻¹

private theorem perronErrorWeight_nonneg {T : ℝ} (hT : 0<T) (z : ℝ) :
    0≤smoothPerronErrorWeight T z := by
  unfold smoothPerronErrorWeight
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (inv_nonneg.mpr (mul_nonneg hT.le (abs_nonneg _)))

private theorem perronErrorWeight_le_one (T z : ℝ) : smoothPerronErrorWeight T z≤1 := by
  unfold smoothPerronErrorWeight
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem friables_eq_factored_criterion {x y : ℝ} {n : ℕ} (hx : 0<x) :
    n∈friables ⌊x⌋₊ y ↔ n∈Nat.factoredNumbers (saddlePrimes y) ∧ (n:ℝ)≤x := by
  rw [mem_friables_iff,Nat.mem_factoredNumbers,Nat.le_floor_iff hx.le]
  constructor
  · rintro ⟨hx',hn,hp⟩
    exact ⟨⟨hn.ne',fun p hq => mem_saddlePrimes.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hq,
        hp p (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩⟩,hx'⟩
  · rintro ⟨⟨hn,hp⟩,hx'⟩
    exact ⟨hx',Nat.pos_of_ne_zero hn,fun p hpr hpd => (mem_saddlePrimes.mp
      (hp p ((Nat.mem_primeFactorsList hn).mpr ⟨hpr,hpd⟩))).2⟩

private theorem perron_indicator_tsum {x : ℝ} (hx : 0<x) (y : ℝ) :
    (∑' n : Nat.factoredNumbers (saddlePrimes y), if (n.val:ℝ)≤x then (1:ℂ) else 0) =
      (friableCountReal x y:ℂ) := by
  classical
  let L := friables ⌊x⌋₊ y
  let e : {n // n∈L} ↪ Nat.factoredNumbers (saddlePrimes y) :=
    ⟨fun n => ⟨n.val,(friables_eq_factored_criterion hx).mp n.property |>.1⟩,
      fun n m h => Subtype.ext (congrArg (fun v : Nat.factoredNumbers (saddlePrimes y) => v.val) h)⟩
  let s := L.attach.map e
  let f (n : Nat.factoredNumbers (saddlePrimes y)) := if (n.val:ℝ)≤x then (1:ℂ) else 0
  have hs (n : Nat.factoredNumbers (saddlePrimes y)) : n∈s ↔ (n.val:ℝ)≤x := by
    constructor
    · intro h
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp h
      exact ((friables_eq_factored_criterion hx).mp w.property).2
    · intro h
      have hn : n.val∈L := (friables_eq_factored_criterion hx).mpr ⟨n.property,h⟩
      exact Finset.mem_map.mpr ⟨⟨n.val,hn⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩
  change (∑' n, f n) = _
  rw [tsum_eq_sum (s:=s) (fun n h => ite_eq_right (fun h' => h ((hs n).mpr h')))]
  have he : (∑ n ∈ s, f n) = ∑ _n ∈ s, (1:ℂ) :=
    Finset.sum_congr rfl (fun n h => ite_eq_left ((hs n).mp h))
  rw [he,Finset.sum_const,Finset.card_map,Finset.card_attach]
  unfold friableCountReal
  push_cast
  simp [L]

/-- HT Lemma 10 proof, Eq. (4.5), on the actual positive friable
integers. It gives a convergent weighted sum for the truncation error
at any positive line abscissa and height. The next HT step estimates
that weighted error and moves the contour to the short central segment. -/
theorem smoothPerronContour_count_error {x a T : ℝ}
    (hx : 0<x) (ha : 0<a) (hT : 0<T) (y : ℝ) :
    ‖smoothPerronContour x y a T - (friableCountReal x y:ℂ)‖ ≤
      2*x^a * ∑' n : Nat.factoredNumbers (saddlePrimes y),
        (n.val:ℝ)^(-a)*smoothPerronErrorWeight T (x/(n.val:ℝ)) := by
  let N := Nat.factoredNumbers (saddlePrimes y)
  let z (n : N) := x/(n.val:ℝ)
  let F (n : N) := smoothPerronScalar a T (z n)
  let G (n : N) := if (n.val:ℝ)≤x then (1:ℂ) else 0
  let W (n : N) := (n.val:ℝ)^(-a)*smoothPerronErrorWeight T (z n)
  have hn (n : N) : (0:ℝ)<n.val := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have hz (n : N) : 0<z n := div_pos hx (hn n)
  have hW₀ (n : N) : 0≤W n := mul_nonneg (by positivity) (perronErrorWeight_nonneg hT _)
  have hW : Summable W := (hasSum_friableRealZeta y ha).summable.of_nonneg_of_le hW₀ (fun n =>
    mul_le_of_le_one_right (by positivity) (perronErrorWeight_le_one T _))
  have hFG (n : N) : ‖F n-G n‖ ≤ (2*x^a)*W n := by
    have H := smoothPerronScalar_error_inclusive (hz n) ha hT
    have he : 1≤z n ↔ (n.val:ℝ)≤x := by
      unfold z
      rw [le_div_iff₀ (hn n),one_mul]
    have hr : (z n)^a = x^a*(n.val:ℝ)^(-a) := by
      unfold z
      rw [div_rpow hx.le (hn n).le,rpow_neg (hn n).le,div_eq_mul_inv]
    simp only [he,hr] at H
    unfold F G W smoothPerronErrorWeight
    simpa only [mul_assoc] using H
  have hFGsum : Summable (fun n => ‖F n-G n‖) := (hW.mul_left (2*x^a)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hFG
  have hG : Summable G := by
    let L := friables ⌊x⌋₊ y
    let e : {n // n∈L} ↪ N :=
      ⟨fun n => ⟨n.val,(friables_eq_factored_criterion hx).mp n.property |>.1⟩,
        fun n m h => Subtype.ext (congrArg (fun v : Nat.factoredNumbers (saddlePrimes y) => v.val) h)⟩
    apply summable_of_ne_finset_zero (s:=L.attach.map e)
    intro n h
    have hn' : ¬(n.val:ℝ)≤x := by
      intro h'
      apply h
      have hnL : n.val∈L := (friables_eq_factored_criterion hx).mpr ⟨n.property,h'⟩
      exact Finset.mem_map.mpr ⟨⟨n.val,hnL⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩
    exact ite_eq_right hn'
  have hF : Summable F := by
    have h := hFGsum.of_norm.add hG
    simpa only [sub_add_cancel] using h
  rw [smoothPerronContour_eq_tsum hx ha y T,← perron_indicator_tsum hx y]
  change ‖(∑' n, F n)-(∑' n, G n)‖ ≤ (2*x^a)*∑' n, W n
  rw [← hF.tsum_sub hG]
  calc
    _ ≤ ∑' n, ‖F n-G n‖ := norm_tsum_le_tsum_norm hFGsum
    _ ≤ ∑' n, (2*x^a)*W n := hFGsum.tsum_le_tsum hFG (hW.mul_left _)
    _ = _ := hW.tsum_mul_left _

end
end Patience.Sharp
