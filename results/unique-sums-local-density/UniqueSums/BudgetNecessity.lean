module

public import UniqueSums.ShortDifference
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # Necessity of the diagonal budget
The finite shell window is normalized by real powers. Floor losses are bounded by
one geometric series, uniformly in the common cell length. -/
namespace UniqueSums
open scoped BigOperators Classical

/-- Uniform bound on the geometric losses along a truncated budget diagonal. -/
theorem geometric_floor_loss {g : ℝ} (hg : 0<g) :
    ∃ R > (0:ℝ), ∀ (h : ℕ) (S : Finset ℕ), (∀ n ∈ S, g*n ≤ h) →
    ∑ n ∈ S, (2:ℝ)^(g*n-(h:ℝ)) ≤ R := by
  let q := (2:ℝ)^g
  have hq : 1<q := Real.one_lt_rpow (by norm_num) hg
  refine ⟨q/(q-1),div_pos (by linarith) (by linarith),?_⟩
  intro h S hS
  by_cases he : S.Nonempty
  · let m := S.max' he
    have hm : m ∈ S := S.max'_mem he
    have hpow (n : ℕ) : (2:ℝ)^(g*n) = q^n := by
      rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
    have hh : q^m ≤ (2:ℝ)^h := by
      rw [←hpow, ← Real.rpow_natCast 2 h]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hS m hm)
    have hsum : ∑ n ∈ S,q^n ≤ ∑ n ∈ Finset.range (m+1),q^n :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (S.le_max' n hn))) (fun n _ _ => pow_nonneg (by linarith) _)
    have hpos : 0 < (2:ℝ)^h := by positivity
    simp_rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,hpow,← Finset.sum_div]
    rw [div_le_div_iff₀ hpos (by linarith : 0<q-1)]
    have hh' := mul_le_mul_of_nonneg_right hsum (by linarith : 0≤q-1)
    rw [geom_sum_mul,pow_succ] at hh'
    nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0≤q)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
    exact div_nonneg (by linarith) (by linarith)

theorem budget_necessary {r : ℕ} (hr : 2 ≤ r) {α : Fin r → ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i, α i=1) {u : DemandArray r α}
    {A : Fin r → Set ℕ} (hreal : Realizes u A) : BoundedBudget u := by
  classical
  obtain ⟨_,hreg,hu,c,hc,hdem⟩ := hreal
  intro i
  let g := 1-α i
  have hg : 0 < g := by
    have hE : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by simp; omega)
    have h := Finset.sum_pos (f := α) (fun j _ => hα j) hE
    have h' := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
    dsimp [g]; linarith
  obtain ⟨n₀,K,_,hK⟩ := finite_short_differences hr hα hs hreg hu i
  obtain ⟨R,hR,hgeo⟩ := geometric_floor_loss hg
  let B := ∑ n ∈ Finset.range n₀,u.demand i n 1
  refine ⟨B+(K+R)/c,?_⟩
  intro h N
  let I := Finset.Ioc h N
  let S := I.filter (fun n => n₀ ≤ n ∧ n-h ≤ ⌊α i*n⌋₊)
  let m := fun n : ℕ => ⌊c*(2:ℝ)^(α i*n-((n-h:ℕ):ℝ))*u.demand i n (n-h)⌋₊
  let w := fun n : ℕ => (2:ℝ)^(g*n-(h:ℝ))
  have hin (n) (hn : n ∈ S) : h<n ∧ n₀≤n ∧ n-h≤⌊α i*n⌋₊ := by
    obtain ⟨hn',hl⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Ioc.mp hn').1,hl⟩
  have hpaid : ∑ n ∈ S,w n * m n ≤ K := by
    apply hK
    · intro n hn; exact ⟨(hin n hn).2.1,(hin n hn).1⟩
    · intro n hn j hl hh
      obtain ⟨hhn,_,hdepth⟩ := hin n hn
      exact hdem i n (n-h) j (by omega) (by omega) hdepth hl hh
  have herrors : ∑ n ∈ S,w n ≤ R := by
    apply hgeo
    intro n hn
    obtain ⟨hn',_,hd⟩ := hin n hn
    have he : ((n-h:ℕ):ℝ) ≤ α i*n := (by exact_mod_cast hd : ((n-h:ℕ):ℝ) ≤ ⌊α i*n⌋₊).trans
       (Nat.floor_le (mul_nonneg (hα i).le (Nat.cast_nonneg _)))
    rw [Nat.cast_sub hn'.le] at he
    dsimp [g]; linarith
  have hfloor (n : ℕ) (hn : n ∈ S) :
      c*u.demand i n (n-h) ≤ w n*m n+w n := by
    let z := c*(2:ℝ)^(α i*n-((n-h:ℕ):ℝ))*u.demand i n (n-h)
    have hz : z ≤ (m n : ℝ)+1 := (Nat.lt_floor_add_one z).le
    have heq : w n * (2:ℝ)^(α i*n-((n-h:ℕ):ℝ)) = 1 := by
      dsimp [w,g]; rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_sub (hin n hn).1.le]
      ring_nf; norm_num
    have hwpos : 0 ≤ w n := Real.rpow_nonneg (by norm_num) _
    calc c*u.demand i n (n-h) = w n*z := by dsimp [z]; linear_combination -(c*u.demand i n (n-h))*heq
         _ ≤ w n*((m n:ℝ)+1) := mul_le_mul_of_nonneg_left hz hwpos
         _ = _ := by ring
  have hlarge : ∑ n ∈ S,u.demand i n (n-h) ≤ (K+R)/c := by
    rw [le_div_iff₀ hc,mul_comm,Finset.mul_sum]
    exact (Finset.sum_le_sum hfloor).trans (by rw [Finset.sum_add_distrib]; linarith)
  let rem := I \ S
  have hrem : ∑ n ∈ rem,u.demand i n (n-h) ≤ B := by
    let small := rem.filter (· < n₀)
    have he : ∑ n ∈ small,u.demand i n (n-h) = ∑ n ∈ rem,u.demand i n (n-h) := by
      apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) _ (fun _ _ => rfl)
      intro n hn
      obtain ⟨hrn,hsmall⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hIn,hSn⟩ := Finset.mem_sdiff.mp hrn
      have hh : ¬n<n₀ := fun h => hsmall (Finset.mem_filter.mpr ⟨hrn,h⟩)
      have hd : ⌊α i*n⌋₊ < n-h := by by_contra! h; exact hSn (Finset.mem_filter.mpr ⟨hIn,by omega,h⟩)
      exact u.beyond i n (n-h) hd
    rw [←he]
    calc ∑ n ∈ small,u.demand i n (n-h) ≤ ∑ n ∈ small,u.demand i n 1 := by
           apply Finset.sum_le_sum; intro n hn
           have hh := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1).1
           exact u.mono i n 1 _ (by omega) (by omega)
         _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_range.mpr
           (Finset.mem_filter.mp hn).2) (fun n _ _ => u.nonneg i n 1)
  change ∑ n ∈ I,u.demand i n (n-h) ≤ _
  rw [←Finset.sum_sdiff (show S ⊆ I from Finset.filter_subset _ _)]
  exact add_le_add hrem hlarge

end UniqueSums
