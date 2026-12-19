module

public import Shellsort.InversionBound
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-! # Positive-cost gaps (Corollary 7)
The index set is defined by the actual earlier-prefix maxima, not the nominal
pass count. The cost statement can then be applied to any resource dominating
the total charge.
-/
open Real Set Finset
namespace Shellsort

noncomputable def paid (n : ℕ) (H : List ℕ) : Finset (Fin H.length) :=
  Finset.univ.filter fun j => 0 < charge n H j

/-- The first gap has a reversed pair on the reversed permutation. -/
theorem paid_nonempty {n : ℕ} {H : List ℕ} (hne : H ≠ [])
    (hb : ∀ h ∈ H, 0 < h ∧ h < n) : (paid n H).Nonempty := by
  cases H with
  | nil => contradiction
  | cons h hs =>
    have hh := hb h (by simp)
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨h, hh.2⟩
    have hij : i < j := hh.1
    have hpair : (i,j) ∈ invPairs h (Fin.revPerm : Equiv.Perm (Fin n)) := by
      simp only [invPairs, mem_filter]
      refine ⟨Finset.mem_univ _, hh.1,?_,Fin.rev_lt_rev.2 hij⟩
      change h ∣ h-0; simp
    have hinv : 0 < invCount h (Fin.revPerm : Equiv.Perm (Fin n)) := card_pos.2 ⟨_,hpair⟩
    let k : Fin (h::hs).length := ⟨0, by simp⟩
    refine ⟨k,mem_filter.2 ⟨mem_univ _,?_⟩⟩
    exact hinv.trans_le (invCount_le_worst [] h _ (by simp))

/-- Every charged index is the first occurrence of its gap. -/
theorem paid_earlier_ne {n : ℕ} {H : List ℕ} {i j : Fin H.length}
    (hj : j ∈ paid n H) (hij : i < j) : H.get i ≠ H.get j := by
  intro he
  have hm : H.get j ∈ H.take j.val := by
    have hi : i.val < (H.take j.val).length := by simp; exact hij
    have hh := List.getElem_mem (l := H.take j.val) hi
    rw [List.getElem_take] at hh
    rwa [←he]
  have hk : 0 < worst n (H.take j.val) (H.get j) := (mem_filter.1 hj).2
  rw [worst_of_mem _ hm] at hk; exact hk.false

theorem paid_card_le_distinct {n : ℕ} (H : List ℕ) :
    (paid n H).card ≤ H.toFinset.card := by
  classical
  have inj : Set.InjOn H.get (paid n H : Set (Fin H.length)) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (paid_earlier_ne hj h he).elim
    · exact h
    · exact (paid_earlier_ne hi h he.symm).elim
  rw [←card_image_of_injOn inj]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.1 ha
  exact List.mem_toFinset.2 (List.get_mem H j)

private theorem log_sq_concave : ConcaveOn ℝ (Ici (exp 1)) (fun x : ℝ => (log x)^2) := by
  have pos (x : ℝ) (hx : x ∈ Ici (exp 1)) : 0 < x := (exp_pos 1).trans_le hx
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _) (f' := fun x => 2*log x/x)
    (f'' := fun x => 2*(1-log x)/x^2)
  · exact fun x hx => ((Real.continuousAt_log (pos x hx).ne').pow 2).continuousWithinAt
  · intro x hx; apply HasDerivAt.hasDerivWithinAt
    have hx' := pos x (interior_subset hx)
    convert (Real.hasDerivAt_log hx'.ne').pow 2 using 1; simp [div_eq_mul_inv]
  · intro x hx; apply HasDerivAt.hasDerivWithinAt
    have hx' := pos x (interior_subset hx)
    convert (((Real.hasDerivAt_log hx'.ne').const_mul 2).div (hasDerivAt_id x) hx'.ne') using 1
    · ext y; rfl
    · simp only [id_eq]; field_simp
  · intro x hx
    have hh : exp 1 ≤ x := interior_subset hx
    have hh' := Real.log_le_log (exp_pos _) hh
    rw [log_exp] at hh'
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

/-- Finite Jensen with equal positive weights, in sum (rather than average) form. -/
private theorem mean_log_sq {ι : Type*} (s : Finset ι) (hn : s.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ s, exp 1 ≤ a i) :
    ∑ i ∈ s, (log (a i))^2 ≤ s.card*(log ((∑ i ∈ s, a i)/s.card))^2 := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.2 hn
  have HH := log_sq_concave.le_map_sum (t := s) (w := fun _ => 1/(s.card:ℝ)) (p := a)
    (fun _ _ => by positivity) (by simp [hp.ne']) ha
  simp only [smul_eq_mul, ←Finset.mul_sum] at HH
  have he (v : ℝ) : 1/(s.card:ℝ)*v=v/s.card := by ring
  rw [he, he, div_le_iff₀ hp] at HH; simpa [mul_comm] using HH


/-- Exact numeric part of Corollary 7 for every budget S covering the actual
earlier-prefix inversion maxima. The network application uses the separate
one-swap resource theorem. -/
theorem paid_budget {n g : ℕ} (H : List ℕ) (hg : g ∈ H)
    (hb : ∀ h ∈ H, 0 < h ∧ h < n) (hng : 2*g ≤ n) (S : ℝ)
    (hS : (∑ j, (charge n H j:ℝ)) ≤ S) :
    let p := ((paid n H).card : ℝ)
    1 ≤ p ∧ n*p/256*(((n:ℝ)/g)^(1/√p)-exp 1) ≤ S := by
  classical
  let s := paid n H
  let p := (s.card:ℝ)
  let a := fun j => (256/(n:ℝ))*(charge n H j:ℝ)
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (hb g hg).1
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (hb g hg).1.trans (hb g hg).2
  have hnr : 2*(g:ℝ) ≤ n := by exact_mod_cast hng
  have ha (j) : 0 ≤ a j := by dsimp [a]; positivity
  have hpos := paid_nonempty (H := H) (fun he => by simp [he] at hg) hb
  have hpc : 1 ≤ s.card := card_pos.2 hpos
  have hp1 : 1 ≤ p := by dsimp [p]; exact_mod_cast hpc
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hs (j : Fin H.length) (hj : j ∉ s) : charge n H j = 0 := by
    by_contra! h
    exact hj (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero h⟩)
  have he₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have hc : ∑ j ∈ s, (charge n H j:ℝ) = ∑ j, (charge n H j:ℝ) :=
    Finset.sum_subset (subset_univ s) (fun j _ hj => by rw [hs j hj]; norm_num)
  let b := fun j => (log (2+a j))^2-(log 2)^2
  have hd : ∑ j ∈ s, b j = ∑ j, b j :=
    Finset.sum_subset (subset_univ s) (fun j _ hj => by simp [b,a,hs j hj])
  have H' := (inversion_bound H (fun h hh => (hb h hh).1) hg hng).1
  have hh (j) : 256*(charge n H j:ℝ)/n = a j := by dsimp [a]; ring
  simp_rw [hh] at H'
  change _ ≤ ∑ j, b j at H'; rw [←hd] at H'
  have low : (log ((n:ℝ)/g))^2 ≤ ∑ j ∈ s, (log (2+a j))^2 := by
    dsimp [b] at H'; rw [sum_sub_distrib] at H'
    simp only [sum_const, nsmul_eq_mul] at H'
    have h1 : 0 ≤ (p-1)*(log 2)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    dsimp [p] at h1; linarith
  have Hsec : ∀ j, (log (2+a j))^2 ≤ (log (exp 1+a j))^2 := by
    intro j
    have hlog := Real.log_le_log (show 0<2+a j by linarith [ha j]) (show 2+a j ≤ exp 1+a j by linarith)
    exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [ha j])) hlog _
  have hmean := mean_log_sq s hpos (fun j => exp 1 + a j) (fun j _ => by linarith [ha j])
  have av : (∑ j ∈ s, (exp 1+a j)) / s.card =
      exp 1 + 256*((∑ j, (charge n H j:ℝ)))/(n*p) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,a,←Finset.mul_sum,hc]
    change (p*exp 1+256/(n:ℝ)*_)/p=_
    field_simp
  rw [av] at hmean
  let c := exp 1 + 256*S/(n*p)
  have hnnp : 0 < (n:ℝ)*p := mul_pos hnp hp
  have hsum : 0 ≤ ∑ j, (charge n H j:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hu : exp 1 + 256*(∑ j, (charge n H j:ℝ))/(n*p) ≤ c := by
    dsimp [c]; gcongr
  have hl : 1 ≤ exp 1+256*(∑ j, (charge n H j:ℝ))/(n*p) := by
    linarith [div_nonneg (mul_nonneg (show (0:ℝ)≤256 by norm_num) hsum) hnnp.le]
  have hu' := pow_le_pow_left₀ (Real.log_nonneg hl) (Real.log_le_log (zero_lt_one.trans_le hl) hu) 2
  have hfin : (log ((n:ℝ)/g))^2 ≤ p*(log c)^2 := (low.trans (sum_le_sum fun j _ => Hsec j)).trans
    (hmean.trans (mul_le_mul_of_nonneg_left hu' hp.le))
  have hroot : log ((n:ℝ)/g) ≤ √p*log c := by
    have he : (√p * log c)^2 = p*(log c)^2 := by rw [mul_pow,Real.sq_sqrt hp.le]
    have hn := mul_nonneg (Real.sqrt_nonneg p) (Real.log_nonneg (hl.trans hu))
    nlinarith only [hfin,he,hn,sq_nonneg (log ((n:ℝ)/g)-√p*log c)]
  have hlog : log ((n:ℝ)/g)*(1/√p) ≤ log c := by
    rw [mul_one_div,div_le_iff₀ (Real.sqrt_pos.2 hp)]; rwa [mul_comm]
  have hpow : ((n:ℝ)/g)^(1/√p) ≤ c := by
    rw [Real.rpow_def_of_pos (div_pos hnp hgp)]
    exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le (hl.trans hu))).1 hlog
  refine ⟨hp1,?_⟩
  change (n:ℝ)*p/256*(_-exp 1) ≤ S
  have Hfinal : (((n:ℝ)/g)^(1/√p)-exp 1)*(n*p) ≤ 256*S :=
    (le_div_iff₀ hnnp).1 (by dsimp [c] at hpow; linarith)
  linarith only [Hfinal]


/-- The fixed-budget family statement, with an explicit admissible constant:
when g=1 and S ≤ C n log² n, the square logarithm is bounded by a constant
depending only on C times the number of distinct gaps. -/
theorem distinct_gap_growth {n : ℕ} (hn : 2 ≤ n) (H : List ℕ)
    (hg : 1 ∈ H) (hb : ∀ h ∈ H, 0 < h ∧ h < n) {S C : ℝ} (hC : 0 ≤ C)
    (hl : (∑ j, (charge n H j : ℝ)) ≤ S) (hu : S ≤ C*n*(log n)^2) :
    (log n)^2 ≤ (6*(exp 1+256*C+1))^2*(H.toFinset.card:ℝ) := by
  obtain ⟨hp1,hcost⟩ := paid_budget H hg hb (by simpa using hn) S hl
  let p : ℝ := (paid n H).card
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let z := log n / √p
  let M := 6*(exp 1+256*C+1)
  have hs := Real.sqrt_pos.2 hp
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hs.le
  have hzL : log n = z*√p := (div_mul_cancel₀ _ hs.ne').symm
  have hL : (log n)^2 = z^2*p := by rw [hzL,mul_pow,Real.sq_sqrt hp.le]
  simp only [Nat.cast_one,div_one, Real.rpow_def_of_pos hnp, mul_one_div] at hcost
  change (n:ℝ)*p/256*(exp z-exp 1) ≤ S at hcost
  rw [hL] at hu
  have he : exp z ≤ exp 1+256*C*z^2 := by
    have hh : exp z * ((n:ℝ)*p) ≤ (exp 1+256*C*z^2)*((n:ℝ)*p) := by linarith only [hcost,hu]
    exact (mul_le_mul_iff_left₀ (mul_pos hnp hp)).1 hh
  have hzm : z ≤ M := by
    by_cases h : z ≤ 1
    · dsimp [M]; linarith [exp_pos 1]
    have h1 : 1 ≤ z^2 := by nlinarith [sq_nonneg (z-1)]
    have hh := Real.pow_div_factorial_le_exp z hz 3
    norm_num at hh
    have e := mul_nonneg (show 0 ≤ exp 1 from (exp_pos 1).le) (sub_nonneg.2 h1)
    have H : z*z^2 ≤ M*z^2 := by dsimp [M]; nlinarith only [hh,he,e,h1]
    exact (mul_le_mul_iff_left₀ (zero_lt_one.trans_le h1)).1 H
  have H1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hzm 2) hp.le
  have hdc : p ≤ (H.toFinset.card:ℝ) := by dsimp [p]; exact_mod_cast paid_card_le_distinct (n:=n) H
  rw [hL]; exact H1.trans (mul_le_mul_of_nonneg_left hdc (sq_nonneg _))

end Shellsort
