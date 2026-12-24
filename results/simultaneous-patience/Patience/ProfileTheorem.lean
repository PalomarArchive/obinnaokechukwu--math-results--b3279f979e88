module
public import Patience.ProfileRanks
/-! # One square grid game realizes the complete logarithmic profile -/
@[expose] public section
namespace Patience
open Real Matrix Filter
noncomputable section

/-- Theorem "One game for all ranks" with explicit cutoff and uniform constant.
One game on Fin N is selected before the rank or player. The rank cost is the
reciprocal of the k-th smallest *positive* probability, including repeated
coordinates. Every equilibrium is the unique fully mixed one. -/
theorem simultaneous_all_rank_profile {N q : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ}
    (hC : 0≤C) (hpoly : (q:ℝ)≤(N:ℝ)^C) :
    ∃ G : Matrix (Fin N) (Fin N) ℝ, IsPayoffGrid q G ∧ UniqueFull G ∧
      ∀ (x y : Fin N → ℝ) (v : ℝ), SaddleAt G x y v → ∀ k : ℕ, 0<k → k≤N →
        |log (rankCost x k)-((N-k:ℕ):ℝ)*log ((q:ℝ)*sqrt N/2)| ≤
          200*(C+1)*N*log (log (N:ℝ)) ∧
        |log (rankCost y k)-((N-k:ℕ):ℝ)*log ((q:ℝ)*sqrt N/2)| ≤
          200*(C+1)*N*log (log (N:ℝ)) := by
  classical
  obtain ⟨J,fi,_,A,M,hnJ,hg,hf,hM,hamp,hband⟩ := Profile.finite_game N q hn hq
  let e := (Fintype.equivFinOfCardEq hnJ).symm
  let G := A.submatrix e e
  let _ : NeZero N := ⟨(lt_of_lt_of_le (by decide : 0<2^128) hn).ne'⟩
  let _ : Nonempty J := ⟨e 0⟩
  have hgu : UniqueFull G := uniqueFull_submatrix hf e e
  have hgg : IsPayoffGrid q G := fun i j => hg (e i) (e j)
  refine ⟨G,hgg,hgu,?_⟩
  intro x y v hs k hkp hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
  obtain ⟨he,hx,hy⟩ := Conversion.individual_profile hq hgg hgu x y v hs n
  simp only [Fintype.card_fin,min_self] at hx hy
  obtain ⟨x',y',v',_,hxpos,hypos,hun⟩ := hgu
  obtain ⟨rfl,rfl,rfl⟩ := hun x y v hs
  have hcard : n+1≤Fintype.card (Fin N) := by simpa only [Fintype.card_fin] using hk
  have h1 := Profile.full_rank_cost hs.1 hxpos hcard
  have h2 := Profile.full_rank_cost hs.2.1 hypos hcard
  have hle (l : ℕ) (hl : l≤Profile.copies N) (hk' : n+1≤l*Profile.blockSize N) :=
    (hband l n hl hk').trans_eq ((gameRankCost_submatrix_equiv e e A (n+1)).symm.trans he)
  have lo1 := Profile.lower_rank_error hn hq hC hpoly hM h1 hamp
    (fun l hl hk' => (hle l hl hk').trans (min_le_left _ _))
  have lo2 := Profile.lower_rank_error hn hq hC hpoly hM h2 hamp
    (fun l hl hk' => (hle l hl hk').trans (min_le_right _ _))
  have up1 := Profile.upper_rank_error hn hq hC hk (zero_le_one.trans h1) hx
  have up2 := Profile.upper_rank_error hn hq hC hk (zero_le_one.trans h2) hy
  change |_-_*Profile.scaleLog q N|≤_ ∧ |_-_*Profile.scaleLog q N|≤_
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [lo1],up1⟩,⟨by linarith only [lo2],up2⟩⟩

end
end Patience
