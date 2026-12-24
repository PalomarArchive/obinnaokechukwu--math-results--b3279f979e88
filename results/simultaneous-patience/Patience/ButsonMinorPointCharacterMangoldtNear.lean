module
public import Patience.ButsonMinorPointCharacterMangoldtTruncation
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Near-integer tail in the actual ordinary Mangoldt Perron error

This is the elementary near block in the initial remainder of
Montgomery–Vaughan, chapter 11, §11.3. We retain the two nearest integers
at full weight; adjacent logarithmic distances are bounded harmonically.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem near_log_lb {x u : ℝ} (hx : 0<x) (hu : 0<u) (huU : u≤2*x) :
    |x-u|/(2*x)≤|log (x/u)| := by
  have h2 : 0<2*x := by positivity
  have hlog : log (u/x) = -log (x/u) := by
    rw [log_div hu.ne' hx.ne',log_div hx.ne' hu.ne']
    ring
  rcases le_total u x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (log_nonneg ((le_div_iff₀ hu).mpr (by simpa using h)))]
    have hh := Real.log_le_sub_one_of_pos (div_pos hu hx)
    rw [hlog] at hh
    have hc : (x-u)/x ≤ log (x/u) := by
      rw [sub_div,div_self hx.ne']
      linarith
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hx (by linarith)).trans hc
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (log_nonpos (div_pos hx hu).le
        ((div_le_iff₀ hu).mpr (by simpa using h)))]
    have hh := Real.log_le_sub_one_of_pos (div_pos hx hu)
    have hc : (u-x)/u ≤ -log (x/u) := by
      rw [sub_div,div_self hu.ne']
      linarith
    rw [neg_sub]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hu huU).trans hc

private theorem nearWeight_le_one (T z : ℝ) : smoothPerronErrorWeight T z≤1 := by
  unfold smoothPerronErrorWeight
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem nearWeight_harmonic {x u k T : ℝ} (hx : 0<x) (hu : 0<u)
    (huU : u≤2*x) (hk : 0<k) (hk' : k≤|x-u|) (hT : 0<T) :
    smoothPerronErrorWeight T (x/u)≤(2*x/T)*k⁻¹ := by
  have hxU : 0<2*x := by positivity
  have hh : 0 < |x-u| := hk.trans_le hk'
  have hz : x/u≠1 := by
    intro h
    have hxu : x=u := by simpa using (div_eq_iff hu.ne').mp h
    simp [hxu] at hh
  rw [smoothPerronErrorWeight,ite_eq_right hz]
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ (T*(k/(2*x)))⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hk' hxU.le).trans (near_log_lb hx hu huU)) hT.le
    _ = _ := by field_simp

/-- A genuinely logarithmic-distance near sum on the actual finite
integer block. The potentially singular two nearest terms contribute
at most two; there is no separation assumption on the real cutoff x. -/
theorem smoothPerronErrorWeight_near_sum {x T : ℝ} (hx : 1≤x) (hT : 0<T)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 ⌊2*x⌋₊) :
    (∑ n ∈ s, smoothPerronErrorWeight T (x/(n:ℝ))) ≤
      2+2*(2*x/T)*(1+log (2*x)) := by
  let k := ⌊x⌋₊
  let N := ⌊2*x⌋₊
  let w (n : ℕ) := smoothPerronErrorWeight T (x/(n:ℝ))
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have hkl : (k:ℝ)≤x := Nat.floor_le hx₀.le
  have hku : x<(k:ℝ)+1 := by simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one x
  have hkN : k≤N := Nat.floor_mono (by linarith)
  let low := s.filter (·<k)
  let mid := s.filter (fun n => k≤n ∧ n≤k+1)
  let high := s.filter (fun n => k+1<n)
  have hs1 (n : ℕ) (hn : n∈s) : (0:ℝ)<n := by
    exact_mod_cast (mem_Icc.mp (hs hn)).1
  have hs2 (n : ℕ) (hn : n∈s) : (n:ℝ)≤2*x :=
    (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (hs hn)).2
  have hN0 : (1:ℝ)≤2*x := by linarith
  have hH : (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹)≤1+log (2*x) := by
    simpa only [N,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_floor_le_one_add_log (2*x) hN0
  have hLow : (∑ n ∈ low, w n)≤(2*x/T)*(1+log (2*x)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [mul_sum]
    refine sum_le_sum_of_injOn (fun n => k-n) ?_ ?_ ?_ ?_
    · intro n hn m hm he
      have hn' := (mem_filter.mp (show n∈low from hn)).2
      have hm' := (mem_filter.mp (show m∈low from hm)).2
      change k-n=k-m at he
      omega
    · intro d hd
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
      have hk' := (mem_filter.mp hn).2
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le ..).trans hkN⟩
    · intro n hn
      have hns := (mem_filter.mp hn).1
      have hnk := (mem_filter.mp hn).2
      have hkn : (0:ℝ)<(k-n:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hnk
      have hh : ((k-n:ℕ):ℝ)≤|x-(n:ℝ)| := by
        rw [Nat.cast_sub hnk.le]
        exact (sub_le_sub_right hkl _).trans (le_abs_self _)
      exact nearWeight_harmonic hx₀ (hs1 n hns) (hs2 n hns) hkn hh hT
    · intro d hd _
      positivity
  have hHigh : (∑ n ∈ high, w n)≤(2*x/T)*(1+log (2*x)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [mul_sum]
    refine sum_le_sum_of_injOn (fun n => n-(k+1)) ?_ ?_ ?_ ?_
    · intro n hn m hm he
      have hn' := (mem_filter.mp (show n∈high from hn)).2
      have hm' := (mem_filter.mp (show m∈high from hm)).2
      change n-(k+1)=m-(k+1) at he
      omega
    · intro d hd
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
      obtain ⟨hns,hnk⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le ..).trans (mem_Icc.mp (hs hns)).2⟩
    · intro n hn
      obtain ⟨hns,hnk⟩ := mem_filter.mp hn
      have hkn : (0:ℝ)<(n-(k+1):ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hnk
      have hh : ((n-(k+1):ℕ):ℝ)≤|x-(n:ℝ)| := by
        rw [Nat.cast_sub hnk.le,Nat.cast_add,Nat.cast_one]
        calc _ ≤ (n:ℝ)-x := sub_le_sub_left hku.le _
             _ ≤ _ := by rw [← neg_sub]; exact neg_le_abs _
      exact nearWeight_harmonic hx₀ (hs1 n hns) (hs2 n hns) hkn hh hT
    · intro d hd _
      positivity
  have hMid : (∑ n ∈ mid,w n)≤2 := by
    calc
      _ ≤ ∑ _ ∈ mid,(1:ℝ) := sum_le_sum fun n _ => nearWeight_le_one T _
      _ = (mid.card:ℝ) := by simp
      _ ≤ 2 := by
        exact_mod_cast ((card_le_card (show mid ⊆ {k,k+1} from by
          intro n hn
          have hh := (mem_filter.mp hn).2
          simp only [mem_insert,mem_singleton]
          omega)).trans (by simp))
  have hdecomp : (∑ n ∈ s,w n) =
      (∑ n ∈ low,w n)+(∑ n ∈ mid,w n)+(∑ n ∈ high,w n) := by
    rw [← sum_filter_add_sum_filter_not s (fun n => n<k) w]
    have hrest : s.filter (fun n => ¬n<k) = mid∪high := by
      ext n
      simp only [mem_filter,mem_union,mid,high]
      by_cases h : n∈s
      · simp [h]
        omega
      · simp [h]
    rw [hrest,sum_union]
    · ring
    · refine disjoint_left.mpr ?_
      intro n hn hm
      have h₁ := (mem_filter.mp hn).2.2
      have h₂ := (mem_filter.mp hm).2
      omega
  rw [hdecomp]
  linarith

end
end Patience.Sharp
