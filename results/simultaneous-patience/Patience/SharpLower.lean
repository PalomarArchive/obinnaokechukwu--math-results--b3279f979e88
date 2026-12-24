module
public import Patience.SharpFinite
public import Patience.SharpFit
public import Patience.SharpLoss
/-! # Lower square-log bound, conditional only on the two explicit matrix/order inputs -/
@[expose] public section
namespace Patience.Sharp
open Real Matrix
noncomputable section

theorem log_controls {N q h : ℕ} (hn : 2^128≤N) (hq : 0<q) (hh : 0<h)
    (hhN : h≤N) {C : ℝ} (hC : 0≤C) (hp : (q:ℝ)≤(N:ℝ)^C) :
    let L := log (2*(N:ℝ))
    1≤L ∧ (Profile.widthLog N:ℝ)≤3*L ∧ 0≤log (2*(h:ℝ)) ∧
    log (2*(h:ℝ))≤L ∧ 0≤log (2*(h:ℝ)*q) ∧ log (2*(h:ℝ)*q)≤(C+1)*L := by
  intro L
  have hNp : 0<(N:ℝ) := by exact_mod_cast hh.trans_le hhN
  have hhp : 0<(h:ℝ) := by exact_mod_cast hh
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hh1 : (1:ℝ)≤h := by exact_mod_cast hh
  have hhN' : (h:ℝ)≤N := by exact_mod_cast hhN
  have hLN : log (N:ℝ)≤L := log_le_log hNp (by linarith)
  have h2h : 1≤2*(h:ℝ) := by linarith
  have hl := log_le_log (by positivity : 0<2*(h:ℝ)) (by linarith : 2*(h:ℝ)≤2*N)
  have hlq := log_le_log (by positivity : 0<(q:ℝ)) hp
  rw [log_rpow hNp] at hlq
  obtain ⟨_,hlK,hKL,_,_⟩ := Profile.length_control N hn
  have hLN1 : 1≤L := by
    have hN4 : (4:ℝ)≤N := by exact_mod_cast ((by decide : 4≤2^128).trans hn)
    have hx := log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num; linarith : (2:ℝ)^2≤N)
    rw [log_pow] at hx; norm_num at hx
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); norm_num at h2
    linarith
  refine ⟨hLN1,by linarith,log_nonneg h2h,hl,log_nonneg (one_le_mul_of_one_le_of_one_le h2h hq1),?_⟩
  rw [log_mul (by positivity) (by positivity)]
  nlinarith only [hl,hlq,mul_le_mul_of_nonneg_left hLN hC]

theorem large_rank_lower {D X H z q k N m n : ℕ} [NeZero N] [NeZero m] [NeZero n]
    {E C : ℝ} (hE : 0≤E) (hC : 0≤C)
    (hord : ∀ x≥X, ∃ h, Orders.Available h ∧ h≤x ∧ x-h≤D*Profile.widthLog x)
    (hprim : ∀ h q : ℕ, H≤h → 0<h → Orders.Available h → 0<q → log (q:ℝ)≤h →
      ∃ (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1))), s.card≤65 ∧
        Finset.univ.gcd (Primitive.minor B)=1 ∧
        (∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20) ∧
        (∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ)) ∧
        (B.submatrix id Fin.castSucc).det ≠ 0 ∧
        Upper.phi q h-E*log (2*h)*log (2*(h:ℝ)*q)≤log |((B.submatrix id Fin.castSucc).det:ℝ)|)
    (hn : 2^128≤N) (hq : 0<q) (hk : k+1≤N) (hm : N≤m) (hn' : N≤n)
    (hp : (q:ℝ)≤(N:ℝ)^C) (hz : C≤z) (hpoly : q≤N^z)
    (hlarge : (reserve z+D+X+H+z+5)*Profile.widthLog N ≤ N-(k+1)) :
    let L := log (2*(N:ℝ))
    Upper.phi q (N-(k+1))-log (min (P q (k+1) m n) (U q (k+1) N))
      ≤ (3*((reserve z+D:ℕ):ℝ)*(C+2)+E*(C+1)+20)*L^2 := by
  intro L
  let d := N-(k+1)
  obtain ⟨h,hav,hh,hH,hhd,hzh,hgap,hfit⟩ :=
    select_order hord hn (Nat.sub_le N (k+1)) hpoly hlarge
  have hhN := hhd.trans (Nat.sub_le _ _)
  have hn2 : 2≤N := (by decide : 2≤2^128).trans hn
  have hNp : 0<(N:ℝ) := by exact_mod_cast hh.trans_le hhN
  have hqp : 0<(q:ℝ) := by exact_mod_cast hq
  obtain ⟨hL,hK,hl0,hl,hlq0,hlq⟩ := log_controls hn hq hh hhN hC hp
  change 1≤L at hL
  change (Profile.widthLog N:ℝ)≤3*L at hK
  change log (2*(h:ℝ))≤L at hl
  change log (2*(h:ℝ)*q)≤(C+1)*L at hlq
  have hlogq := log_le_log hqp hp
  rw [log_rpow hNp] at hlogq
  have hzlog : log (q:ℝ)≤h := by
    have hLnK := (Profile.length_control N hn).2.1
    have hz' : (z:ℝ)*(Profile.widthLog N:ℝ)≤h := by exact_mod_cast hzh
    exact hlogq.trans ((mul_le_mul hz hLnK (log_nonneg (by exact_mod_cast hh.trans_le hhN : (1:ℝ)≤N)) (by positivity)).trans hz')
  obtain ⟨B,s,hs,hprim',hb,hg,_,hdet⟩ := hprim h q hH hh hav hq hzlog
  have hlow := finite_from_minor hn hh hq hm hn' hfit hk B s hs hprim' hb hg hdet
  have hden := denominator_loss (Nat.sub_le N (Profile.allowance N)) hn2
  change log (16*(Profile.room N:ℝ)^2+1)≤20*L at hden
  have hphi := phi_increment hn2 hC hh hhd (Nat.sub_le _ _) hq hp
  change Upper.phi q d-Upper.phi q h ≤ ((d-h:ℕ):ℝ)*((C+1)*L+1) at hphi
  let W := ((reserve z+D:ℕ):ℝ)
  have hgap' : ((d-h:ℕ):ℝ)≤ W*(Profile.widthLog N:ℝ) := by dsimp only [W]; exact_mod_cast hgap
  have hgapL := hgap'.trans (mul_le_mul_of_nonneg_left hK (show 0≤W from Nat.cast_nonneg _))
  have hf : (C+1)*L+1≤(C+2)*L := by linarith
  have h1 := mul_le_mul hgapL hf (by positivity : 0≤(C+1)*L+1) (by positivity : 0≤W*(3*L))
  have h2 := mul_le_mul hl hlq hlq0 (by linarith : 0≤L)
  have hl2 : L≤L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0≤L)]
  change Upper.phi q d-_≤(3*W*(C+2)+E*(C+1)+20)*L^2
  nlinarith only [hphi,h1,mul_le_mul_of_nonneg_left h2 hE,hden,hl2,hlow]
end
end Patience.Sharp
