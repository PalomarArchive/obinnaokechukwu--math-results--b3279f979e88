module
public import Patience.ProfileLogs
public import Patience.EqualizerProfileChain
public import Patience.EqualizerProfilePlayers
/-! # One full equilibrium controls all ranks at every sufficiently large order -/
@[expose] public section
namespace Patience.Profile
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section

set_option maxRecDepth 12000 in
/-- The same game, before every rank and block cutoff are chosen. The scalar
M is the actual largest inverse coefficient of the concrete grid amplifier. -/
theorem finite_game (N q : ℕ) (hn : 2^128≤N) (hq : 0<q) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (G : Matrix J J ℝ) (M : ℝ),
    Fintype.card J=N ∧ IsPayoffGrid q G ∧ UniqueFull G ∧ 1≤M ∧
    let r := blockSide N
    ((q:ℝ)*r/2)^(r*(r-1)-1)/(r:ℝ) ≤ M ∧
    ∀ l k : ℕ, l≤copies N → k+1 ≤ l*blockSize N →
      M^(copies N)/(M^l*Conversion.bandFactor (room N) (guard N)) ≤ gameRankCost G (k+1) := by
  classical
  obtain ⟨hr,hav,_,_,_⟩ := block_selection N hn
  obtain ⟨I,fi,di,A,a,b,hI,hu,hgrid,hmax,hbig⟩ := core_of_available hr hq hav
  let M := |A⁻¹ a b|
  have hrp : 0<(blockSide N:ℝ) := by exact_mod_cast (by omega : 0<blockSide N)
  have hMp : (0:ℝ)<M := (by positivity : 0<((q:ℝ)*blockSide N/2)^(blockSide N*(blockSide N-1)-1)/(blockSide N:ℝ)).trans_le hbig
  have hMi : (1:ℤ)≤M := by exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast hMp : (0:ℤ)<M))
  obtain ⟨ht,_,hN,hh,_⟩ := pack N hn
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  change copies N = s+1 at hs
  change Fintype.card I=blockSize N at hI
  have hcard : (s+1)*Fintype.card I+slack N=room N := by
    rw [hI, ←hs, room]; omega
  obtain ⟨G,hG,hF,hB⟩ := Conversion.chain_profile (s:=s) (p:=slack N) (h:=guard N) hq
    (by rw [hI,←hs]; exact hh) A hu hgrid a b M hMi hmax rfl
  refine ⟨Conversion.Actions ((Fin (s+1) × I) ⊕ Fin (slack N)) (guard N),inferInstance,inferInstance,G,M,?_,hG,hF,by exact_mod_cast hMi,hbig,?_⟩
  · rw [Conversion.card_actions]; simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [hI,←hs]; exact hN
  · intro l k hl hk
    rw [hs] at hl ⊢
    rw [←hcard]
    apply hB l k hl
    simpa only [hI] using hk

end
end Patience.Profile
