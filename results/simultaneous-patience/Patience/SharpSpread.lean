module
public import Patience.SharpExternal

/-! # Probability spread in exact optimal play (§6.1) -/

@[expose] public section
namespace Patience.Sharp
open Filter Real Finset Matrix
open scoped Topology
noncomputable section

/-- The maximum probability times the reciprocal least positive coordinate.
Zeros contribute neither to the minimum nor to this ratio. -/
def probabilitySpread {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  sSup (Set.range p) * rankCost p 1

private theorem maxProbability_pos {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : IsMixed p) :
    1/(n:ℝ) ≤ sSup (Set.range p) ∧ sSup (Set.range p) ≤ 1 := by
  have hf := Set.finite_range p
  obtain ⟨i,hi⟩ := ((Set.range_nonempty p).isGreatest_csSup hf).1
  have hs : (∑ _j : Fin n, sSup (Set.range p)) = (n:ℝ)*sSup (Set.range p) := by simp
  have hmax' (j : Fin n) : p j ≤ sSup (Set.range p) :=
    ((Set.range_nonempty p).isGreatest_csSup hf).2 ⟨j,rfl⟩
  have hN : (0:ℝ)<n := by exact_mod_cast (NeZero.pos n)
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hmax' j)
  rw [hp.2,hs] at hle
  refine ⟨(div_le_iff₀ hN).mpr (by linarith),?_⟩
  rw [← hi]
  simpa [hp.2] using Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

theorem probabilitySpread_compare {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : IsMixed p) :
    rankCost p 1 / n ≤ probabilitySpread p ∧ probabilitySpread p ≤ rankCost p 1 := by
  obtain ⟨h₁,h₂⟩ := maxProbability_pos hp
  have h := rankCost_nonneg p 1
  exact ⟨by simpa [probabilitySpread,div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right h₁ h,
    by simpa [probabilitySpread] using mul_le_mul_of_nonneg_right h₂ h⟩

/-- The minimized spread on each side in one game, then the smaller of
the two requirements. Both players optimize among all optimal choices. -/
def gameSpread {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  min (sInf (probabilitySpread '' optimalRows G)) (sInf (probabilitySpread '' optimalCols G))

/-- Worst forced probability spread, over actual square grid matrices. -/
def worstSpread (q n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun A : Grid q n n => gameSpread (gridPayoff A))

private theorem inf_spread_compare {n : ℕ} [NeZero n] {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hmix : ∀ p ∈ S, IsMixed p) :
    sInf ((fun p => rankCost p 1) '' S) / n ≤ sInf (probabilitySpread '' S) ∧
    sInf (probabilitySpread '' S) ≤ sInf ((fun p => rankCost p 1) '' S) := by
  have hb : BddBelow ((fun p => rankCost p 1) '' S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,_,rfl⟩
    exact rankCost_nonneg p 1
  have hc : BddBelow (probabilitySpread '' S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (div_nonneg (rankCost_nonneg p 1) (Nat.cast_nonneg _)).trans
      (probabilitySpread_compare (hmix p hp)).1
  constructor
  · apply le_csInf (hne.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact (div_le_div_of_nonneg_right (csInf_le hb ⟨p,hp,rfl⟩) (Nat.cast_nonneg _)).trans
      (probabilitySpread_compare (hmix p hp)).1
  · apply le_csInf (hne.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact (csInf_le hc ⟨p,hp,rfl⟩).trans (probabilitySpread_compare (hmix p hp)).2

theorem gameSpread_compare {n : ℕ} [NeZero n] (G : Matrix (Fin n) (Fin n) ℝ) :
    gameRankCost G 1 / n ≤ gameSpread G ∧ gameSpread G ≤ gameRankCost G 1 := by
  obtain ⟨x,y,v,h⟩ := exists_saddleAt G
  obtain ⟨hl,hu⟩ := inf_spread_compare (S:=optimalRows G) ⟨x,y,v,h⟩
    (fun _ ⟨_,_,hp⟩ => hp.1)
  obtain ⟨hl',hu'⟩ := inf_spread_compare (S:=optimalCols G) ⟨y,x,v,h⟩
    (fun _ ⟨_,_,hp⟩ => hp.2.1)
  change rowRankInf G 1/n ≤ _ at hl
  change colRankInf G 1/n ≤ _ at hl'
  exact ⟨le_min ((div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hl)
    ((div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hl'), min_le_min hu hu'⟩

/-- Literal comparison for the two separately optimized strategy costs. -/
theorem worstSpread_compare (q n : ℕ) [NeZero n] :
    P q 1 n n / n ≤ worstSpread q n ∧ worstSpread q n ≤ P q 1 n n := by
  obtain ⟨A,hA⟩ := P_attained q 1 n n
  refine ⟨?_,?_⟩
  · rw [hA]
    exact (gameSpread_compare _).1.trans (Finset.le_sup' (fun B : Grid q n n => gameSpread (gridPayoff B)) (Finset.mem_univ A))
  · apply Finset.sup'_le
    intro B _
    exact (gameSpread_compare _).2.trans (gameRankCost_le_P (gridPayoff_isPayoffGrid B) 1)

/-- The asserted all-orders squared-log error for the actual worst forced
ratio, with exactly the same external assumption as the source rate. -/
theorem worstSpread_sharp_of_ternary (h : TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ) ≤ (n:ℝ)^C →
      |log (worstSpread q n)-Upper.phi q n| ≤ K*(log (2*(n:ℝ)))^2 := by
  obtain ⟨K,hK,he⟩ := prescribed_rank_sharp_of_ternary h hC
  refine ⟨K+C+3,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (2^128:ℕ)] with n hs hn q hq hpoly
  let L := log (2*(n:ℝ))
  have hn2 : 2≤n := (by decide : 2≤2^128).trans hn
  let _ : NeZero n := ⟨by omega⟩
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp0 : 0<P q 1 n n := hnR.trans_le (by
    simpa using (min_order_le_P_rect (m:=n) (n:=n) (k:=1) hq (by decide) (by simp; omega)))
  obtain ⟨hl,hu⟩ := worstSpread_compare q n
  have hW := (div_pos hp0 hnR).trans_le hl
  have hl' := log_le_log (div_pos hp0 hnR) hl
  rw [log_div hp0.ne' hnR.ne'] at hl'
  have hu' := log_le_log hW hu
  obtain ⟨hlo,hup⟩ := abs_le.mp ((hs q 1 n n (min_self n) hq hpoly (by decide) (by omega)).1)
  have hh := phi_increment hn2 hC.le (show 0<n-1 by omega) (Nat.sub_le n 1) le_rfl hq hpoly
  have hmono : Upper.phi q (n-1) ≤ Upper.phi q n := by
    have hQ : (1:ℝ)≤q := by exact_mod_cast hq
    have hd : (4:ℝ)≤((n-1:ℕ):ℝ) := by exact_mod_cast (show 4≤n-1 by omega)
    have hS : 2≤sqrt (↑(n-1):ℝ) := le_sqrt_of_sq_le (by nlinarith)
    have hb : 1 ≤ (q:ℝ)*sqrt (↑(n-1):ℝ)/2 := by nlinarith [mul_le_mul_of_nonneg_right hQ (sqrt_nonneg (↑(n-1):ℝ))]
    unfold Upper.phi
    exact mul_le_mul (by exact_mod_cast Nat.sub_le n 1)
      (log_le_log (zero_lt_one.trans_le hb) (by gcongr; exact_mod_cast Nat.sub_le n 1))
      (log_nonneg hb) hnR.le
  obtain ⟨hL,_,_,_,_,_⟩ := log_controls (h:=n) hn hq (by omega) le_rfl hC.le hpoly
  change 1≤L at hL
  have hL2 : L≤L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0≤L by linarith)]
  have hlogn : log (n:ℝ) ≤ L := log_le_log hnR (by linarith)
  change Upper.phi q n-Upper.phi q (n-1) ≤ ((n-(n-1):ℕ):ℝ)*((C+1)*L+1) at hh
  rw [show n-(n-1)=1 by omega,Nat.cast_one,one_mul] at hh
  change |log (worstSpread q n)-Upper.phi q n| ≤ (K+C+3)*L^2
  change -(K*L^2) ≤ log (P q 1 n n)-Upper.phi q (n-1) at hlo
  change log (P q 1 n n)-Upper.phi q (n-1) ≤ K*L^2 at hup
  rw [abs_le]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hL2 hC.le],by nlinarith⟩

end
end Patience.Sharp
