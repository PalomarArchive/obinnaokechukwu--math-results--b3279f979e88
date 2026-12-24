module
public import Patience.ProfileBudget
public import Patience.ProfileFinite
public import Patience.UpperLog
/-! # Lower and upper errors for each coordinate rank -/
@[expose] public section
namespace Patience.Profile
open Real
noncomputable section

theorem full_rank_cost {I : Type*} [Fintype I] {p : I → ℝ} (hm : IsMixed p)
    (hp : ∀ i,0<p i) {k : ℕ} (hk : k+1≤Fintype.card I) : 1≤rankCost p (k+1) := by
  classical
  have hs : positiveSupport p=Finset.univ := Finset.ext (by simp [hp])
  have hl : k<(positiveCoords p).length := by simpa [length_positiveCoords,hs] using hk
  rw [rankCost,←one_div,le_div_iff₀ (rankProb_succ_pos p hl),one_mul,rankProb_succ_of_lt p hl]
  obtain ⟨a,_,ha⟩ := (mem_positiveCoords p).mp (List.getElem_mem (l:=positiveCoords p) (n:=k) hl)
  rw [←ha,←hm.2]
  exact Finset.single_le_sum (fun i _ => hm.1 i) (Finset.mem_univ a)

theorem lower_rank_error {N q k : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ} (hC : 0≤C)
    (hpoly : (q:ℝ)≤(N:ℝ)^C) {M Z : ℝ} (hM : 1≤M) (hZ : 1≤Z)
    (hamp : ((q:ℝ)*blockSide N/2)^(blockSide N*(blockSide N-1)-1)/(blockSide N:ℝ)≤M)
    (hcost : ∀ l : ℕ, l≤copies N → k+1≤l*blockSize N →
      M^(copies N)/(M^l*Conversion.bandFactor (room N) (guard N))≤Z) :
    ((N-(k+1):ℕ):ℝ)*scaleLog q N-log Z≤200*(C+1)*N*log (log (N:ℝ)) := by
  have hgain := block_log_gain hn hq hC hpoly hamp
  obtain ⟨_,hs,he,_,_⟩ := pack N hn
  by_cases hf : k+1≤copies N*blockSize N
  · obtain ⟨l,hl,hk,hr⟩ := cover_rank N (k+1) hn (by omega) hf
    apply loss_budget hn hq hC hpoly hgain _ hr
    · have hMp : 0<M := zero_lt_one.trans_le hM
      obtain ⟨hFp,hF⟩ := factor_control N hn
      have hx := log_le_log (div_pos (pow_pos hMp _) (mul_pos (pow_pos hMp _) hFp)) (hcost l hl hk)
      rw [log_div (pow_pos hMp _).ne' (mul_pos (pow_pos hMp _) hFp).ne',
        log_mul (pow_pos hMp _).ne' hFp.ne',log_pow,log_pow] at hx
      rw [Nat.cast_sub hl]
      linarith only [hF,hx]
    · exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by omega)
  · apply loss_budget (j:=0) hn hq hC hpoly hgain (by simp) (by simp; omega)
    simp only [Nat.cast_zero,zero_mul,zero_sub]
    linarith [log_nonneg hZ,Nat.cast_nonneg (α:=ℝ) N]

theorem upper_rank_error {N q k : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ} (hC : 0≤C)
    (hk : k+1≤N) {Z : ℝ} (hp : 0≤Z)
    (hu : Z≤((k+1:ℕ):ℝ)*(1+((N-(k+1):ℕ):ℝ)*Upper.minorBound q (N-(k+1)))) :
    log Z-((N-(k+1):ℕ):ℝ)*scaleLog q N≤200*(C+1)*N*log (log (N:ℝ)) := by
  have hx := Upper.log_le_phi_of_rankBound (by exact_mod_cast hq : (1:ℝ)≤q) (Nat.succ_pos k) hk hp hu
  let d := N-(k+1)
  have hphi : Upper.phi q d≤(d:ℝ)*scaleLog q N := by
    by_cases hd : d=0
    · simp [Upper.phi,hd]
    · have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hdl : (d:ℝ)≤N := by exact_mod_cast Nat.sub_le N (k+1)
      unfold Upper.phi scaleLog
      apply mul_le_mul_of_nonneg_left _ hd0.le
      apply log_le_log (by positivity)
      gcongr
  have hn0 : 0<(N:ℝ) := by exact_mod_cast ((by decide : 0<2^128).trans_le hn)
  have hz := (length_control N hn).1
  have hh : (8:ℝ)≤200*(C+1)*log (log (N:ℝ)) := by
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hz)]
  change log Z≤Upper.phi q d+4*log (2*(N:ℝ)) at hx
  change log Z-(d:ℝ)*scaleLog q N≤_
  nlinarith only [hx,hphi,log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hn0),
    mul_le_mul_of_nonneg_right hh hn0.le]
end
end Patience.Profile
