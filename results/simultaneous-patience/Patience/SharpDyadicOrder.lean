module
public import Patience.SharpLower

/-! # The exact reserve in the source's independent dyadic sequence -/

@[expose] public section
namespace Patience.Sharp
open Real Matrix
noncomputable section

/-- Push the actual primitive matrix through integral completion and binary
encoding. The maximum is attained, not a symbolic amplification hypothesis. -/
theorem amplifier_of_primitive_exact_order {h q : ℕ} (hh : 0<h) (hq : 0<q) (V : ℝ)
    (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1))) (hs : s.card≤65)
    (hp : Finset.univ.gcd (Primitive.minor B)=1)
    (hb : ∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20)
    (hg : ∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ))
    (hv : V≤log |((B.submatrix id Fin.castSucc).det:ℝ)|) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ) (a b : I),
      Fintype.card I ≤ h+1+66*(1+4*Primitive.encodingBits h q) ∧ IsUnit A ∧
      IsPayoffGrid q (Conversion.realMatrix A) ∧
      (∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) ∧ 0 < |(Conversion.realMatrix A⁻¹) a b| ∧
      V≤log |(Conversion.realMatrix A⁻¹) a b| := by
  classical
  obtain ⟨I,fi,di,A,hc,hd,hg',i,hi⟩ := Primitive.grid_inverse_of_primitive hh hq B s hp hb hg
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun p : I×I => |A⁻¹ p.1 p.2|) Finset.univ_nonempty
  have hu := (Matrix.isUnit_iff_isUnit_det A).2 (hd ▸ isUnit_one)
  have hU := Matrix.isUnit_nonsing_inv_iff.mpr hu
  obtain ⟨j,hj⟩ : ∃ j, A⁻¹ i j ≠ 0 := by
    by_contra! hh'; exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hh')
  have hmax' (a b : I) : |A⁻¹ a b| ≤ |A⁻¹ p.1 p.2| := hmax (a,b) (Finset.mem_univ _)
  have hm : 1 ≤ |A⁻¹ p.1 p.2| := (Int.one_le_abs hj).trans (hmax' i j)
  have hm' : (1:ℝ)≤|(Conversion.realMatrix A⁻¹) p.1 p.2| := by change 1 ≤ |((A⁻¹ p.1 p.2:ℤ):ℝ)|; exact_mod_cast hm
  refine ⟨I,fi,di,A,p.1,p.2,hc.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)) _),
    hu,?_,hmax',zero_lt_one.trans_le hm',?_⟩
  · intro a b
    obtain ⟨h0,h1⟩ := hg' a b
    exact ⟨(A a b).toNat,by omega,by change ((A a b : ℤ):ℝ)=_; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩
  · by_cases hz : (B.submatrix id Fin.castSucc).det=0
    · simp [hz] at hv; exact hv.trans (log_nonneg hm')
    · refine hv.trans (log_le_log (abs_pos.mpr (by exact_mod_cast hz)) ?_)
      rw [←hi]; change |((A⁻¹ i i:ℤ):ℝ)| ≤ |((A⁻¹ p.1 p.2:ℤ):ℝ)|; exact_mod_cast hmax' i i

theorem finite_from_minor_exact_order {h q N k m n : ℕ} [NeZero N] [NeZero m] [NeZero n]
    (hn : 2^128≤N) (hh : 0<h) (hq : 0<q) (hm : N≤m) (hn' : N≤n)
    (hfit : h+1+66*(1+4*Primitive.encodingBits h q)+Profile.allowance N ≤ N-(k+1))
    (hk : k+1≤N) {V : ℝ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1)))
    (hs : s.card≤65) (hp : Finset.univ.gcd (Primitive.minor B)=1)
    (hb : ∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20)
    (hg : ∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ))
    (hv : V≤log |((B.submatrix id Fin.castSucc).det:ℝ)|) :
    V-log (16*(Profile.room N:ℝ)^2+1)≤log (min (P q (k+1) m n) (U q (k+1) N)) := by
  obtain ⟨I,fi,di,A,a,b,hcard,hu,hgrid,hmax,hpos,hbig⟩ := amplifier_of_primitive_exact_order hh hq V B s hs hp hb hg hv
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

/-- The exact sequence in §6.1, with `z = ⌈C⌉₊`. -/
def dyadicSize (z a : ℕ) : ℕ := 2^a + (20000+1000*z)*a

theorem dyadicSize_fit {z a q : ℕ} (ha : 2 ≤ a) (hN : dyadicSize z a ≤ 2^(a+1))
    (hq : q ≤ (dyadicSize z a)^z) :
    2^a+1+66*(1+4*Primitive.encodingBits (2^a) q)+Profile.allowance (dyadicSize z a)
      ≤ dyadicSize z a-1 := by
  let h : ℕ := 2^a
  let N := dyadicSize z a
  let K := max 20 z
  have hq' : q ≤ 2^(K*(a+1)) := by
    calc q ≤ N^z := hq
         _ ≤ (2^(a+1))^z := Nat.pow_le_pow_left hN z
         _ ≤ (2^(a+1))^K := Nat.pow_le_pow_right (by positivity) (le_max_right ..)
         _ = _ := by rw [← pow_mul,Nat.mul_comm (a+1)]
  have hh20 : h^20 ≤ 2^(K*(a+1)) := by
    dsimp [h]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hk : 20 ≤ K := le_max_left ..
    nlinarith
  have hhq : h*max q (h^20) ≤ 2^(a+K*(a+1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul le_rfl (max_le hq' hh20)
  have hp : 1+h*max q (h^20) < 2^((K+1)*(a+1)) := by
    rw [show (K+1)*(a+1)=a+K*(a+1)+1 by ring,pow_succ (2:ℕ) (a+K*(a+1))]
    have hp : 2 ≤ (2:ℕ)^(a+K*(a+1)) := by
      simpa using Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 1≤a+K*(a+1) by omega)
    omega
  have hbits : Primitive.encodingBits h q ≤ (K+1)*(a+1) :=
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hp)
  have hlog : Nat.log 2 N ≤ a+1 := by
    simpa [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hN
  have hg : Profile.allowance N ≤ 8*(6*(a+1+8)+1)+1 := by
    unfold Profile.allowance Profile.guard
    omega
  have hs : 66*(1+4*Primitive.encodingBits h q)+Profile.allowance N + 2 ≤
      (20000+1000*z)*a := by
    have hb : (K+1)*(a+1) ≤ (K+1)*(2*a) :=
      Nat.mul_le_mul_left _ (by omega)
    have hk : K=20 ∨ K=z := by dsimp [K]; omega
    rcases hk with hk|hk
    · rw [hk] at hb hbits
      nlinarith
    · rw [hk] at hb hbits
      nlinarith
  change h+1+66*(1+4*Primitive.encodingBits h q)+Profile.allowance N ≤ N-1
  have hN' : N = h+(20000+1000*z)*a := rfl
  omega

end
end Patience.Sharp
