module
public import Patience.SharpInputs
/-! # From a large primitive first minor to the two actual game extrema -/
@[expose] public section
namespace Patience.Sharp
open Real Matrix
noncomputable section

theorem finite_from_minor {h q N k m n : ℕ} [NeZero N] [NeZero m] [NeZero n]
    (hn : 2^128≤N) (hh : 0<h) (hq : 0<q) (hm : N≤m) (hn' : N≤n)
    (hfit : h+1+66*(5+84*(Nat.log 2 (h*q)+1))+Profile.allowance N ≤ N-(k+1))
    (hk : k+1≤N) {V : ℝ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1)))
    (hs : s.card≤65) (hp : Finset.univ.gcd (Primitive.minor B)=1)
    (hb : ∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20)
    (hg : ∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ))
    (hv : V≤log |((B.submatrix id Fin.castSucc).det:ℝ)|) :
    V-log (16*(Profile.room N:ℝ)^2+1)≤log (min (P q (k+1) m n) (U q (k+1) N)) := by
  obtain ⟨I,fi,di,A,a,b,hcard,hu,hgrid,hmax,hpos,hbig⟩ := amplifier_of_primitive hh hq V B s hs hp hb hg hv
  let p := Profile.room N - Fintype.card I
  have hr : Profile.room N=N-Profile.allowance N := rfl
  have hcp : k+1≤p := by dsimp only [p]; omega
  have hcardp : Fintype.card I+p=Profile.room N := by dsimp only [p]; omega
  obtain ⟨_,_,he,hsize,_⟩ := Profile.pack N hn
  have hroom : Profile.copies N*Profile.blockSize N+Profile.slack N = Profile.room N := by omega
  rw [hroom] at hsize he
  have hhN : Fintype.card I+p+8*(6*Profile.guard N+1)+1=N := by
    rw [hcardp]; unfold Profile.allowance at he; omega
  have hlow := Conversion.prescribed_rank_lower hq (hcardp ▸ hsize) hcp hhN hm hn' A hu hgrid a b hmax
  change |(Conversion.realMatrix A⁻¹) a b|/(16*((Fintype.card I+p:ℕ):ℝ)^2+1)≤_ ∧ _ at hlow
  rw [hcardp] at hlow
  have hlo := le_min hlow.2 hlow.1
  have hD : 0<16*(Profile.room N:ℝ)^2+1 := by positivity
  have hl := log_le_log (div_pos hpos hD) hlo
  rw [log_div hpos.ne' hD.ne'] at hl
  linarith only [hbig,hl]
end
end Patience.Sharp
