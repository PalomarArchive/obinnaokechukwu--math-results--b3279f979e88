module
public import Patience.EqualizerVotingInverse
public import Patience.EqualizerVotingMaximum
public import Patience.SharpFinite
/-! # A large primitive minor yields two certified minimum voting totals at the exact order -/
open Matrix Real
open scoped Matrix BigOperators
namespace Patience.Voting
open Conversion

/-- The first minor, the gcd condition and both entry bounds refer to the
very same matrix. The unused actions are identity padding before conversion. -/
public theorem voting_from_minor {h N : ℕ} (hn : 2^128≤N) (hh : 0<h)
    (hfit : h+1+66*(5+84*(Nat.log 2 h+1))+Profile.allowance N ≤ N)
    {V : ℝ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1)))
    (hs : s.card≤65) (hp : Finset.univ.gcd (Primitive.minor B)=1)
    (hb : ∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20)
    (hg : ∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤1)
    (hv : V≤log |((B.submatrix id Fin.castSucc).det:ℝ)|) : 0<W N ∧ V≤log (W N:ℝ) := by
  obtain ⟨I,fi,di,A,a,b,hcard,hu,hgrid,hmax,hpos,hbig⟩ :=
    Sharp.amplifier_of_primitive (q:=1) hh (by decide) V B s hs hp hb hg hv
  simp only [Nat.mul_one] at hcard
  let p := Profile.room N-Fintype.card I
  let J := I ⊕ Fin p
  obtain ⟨_,_,he,hsize,_⟩ := Profile.pack N hn
  have hr : Profile.room N=N-Profile.allowance N := rfl
  have hroom : Profile.copies N*Profile.blockSize N+Profile.slack N=Profile.room N := by omega
  rw [hroom] at he hsize
  have hcardp : Fintype.card J=Profile.room N := by simp only [J,Fintype.card_sum,Fintype.card_fin,p]; omega
  have hN : Fintype.card (Actions J (Profile.guard N))=N := by
    rw [card_actions,hcardp]; unfold Profile.allowance at he; omega
  obtain ⟨_,Y,_,hY,_,_,hamp⟩ := inverse_to_votes (Profile.guard N) (hcardp ▸ hsize)
    (padIdentity A p) (padIdentity_unit hu p) (padIdentity_grid 1 (by decide) A hgrid p)
    (.inl a) (.inl b) (padIdentity_max hu a b hmax p)
  rw [padIdentity_inv hu] at hamp
  have H : |(realMatrix A⁻¹) a b| ≤ (W N:ℝ) := by
    refine hamp.trans ?_
    exact_mod_cast certified_le_W hN hY
  exact ⟨by exact_mod_cast hpos.trans_le H, hbig.trans (log_le_log hpos H)⟩
end Patience.Voting
