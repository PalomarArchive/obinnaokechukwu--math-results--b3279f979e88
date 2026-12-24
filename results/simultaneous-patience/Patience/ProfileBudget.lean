module
public import Patience.ProfileGain
public import Patience.ProfileFactor
/-! # Budget the three losses in the common-game lower profile -/
@[expose] public section
namespace Patience.Profile
open Real
noncomputable section

theorem loss_budget {N q k j : ℕ} (hn : 2^128≤N) (hq : 0<q) {C : ℝ} (hC : 0≤C)
    (hpoly : (q:ℝ)≤(N:ℝ)^C) {M Z : ℝ}
    (hgain : (blockSize N:ℝ)*scaleLog q N-(blockSize N:ℝ)*(3*C+12)*log (log (N:ℝ))≤log M)
    (hfit : j*blockSize N≤N) (hround : N-k≤j*blockSize N+allowance N+2*blockSize N)
    (hZ : (j:ℝ)*log M-40*N≤log Z) :
    ((N-k:ℕ):ℝ)*scaleLog q N-log Z≤200*(C+1)*N*log (log (N:ℝ)) := by
  let K := (widthLog N:ℝ)
  let u := (blockSize N:ℝ)
  let b := (allowance N:ℝ)
  let z := log (log (N:ℝ))
  let a := scaleLog q N
  have hKr : 0≤K := Nat.cast_nonneg _
  have hN0 : (0:ℝ)≤N := Nat.cast_nonneg _
  have hu : 0≤u := Nat.cast_nonneg _
  have hb : 0≤b := Nat.cast_nonneg _
  obtain ⟨ha,ha'⟩ := scale_control hn hq C hC hpoly
  change 0≤a at ha
  change a≤(C+1)*K at ha'
  obtain ⟨hz,_,_,_,hK2⟩ := length_control N hn
  change 1≤z at hz
  change K^2≤N at hK2
  have huK : u*K≤2*N := by dsimp only [u,K]; exact_mod_cast (block_selection N hn).2.2.2.1
  have hbK : b≤60*K := by dsimp only [b,K]; exact_mod_cast (pack N hn).2.2.2.2
  have hbound : (b+2*u)*K≤64*N := by
    nlinarith only [mul_le_mul_of_nonneg_right hbK hKr,hK2,huK]
  have hbd : (b+2*u)*a≤64*(C+1)*N := by
    nlinarith only [mul_le_mul_of_nonneg_left ha' (by linarith : 0≤b+2*u),
      mul_le_mul_of_nonneg_right hbound (by linarith : 0≤C+1)]
  have hfit' : (j:ℝ)*u≤N := by dsimp only [u]; exact_mod_cast hfit
  have hround' : ((N-k:ℕ):ℝ)≤(j:ℝ)*u+b+2*u := by dsimp only [u,b]; exact_mod_cast hround
  change u*a-u*(3*C+12)*z≤log M at hgain
  have he : (j:ℝ)*u*((3*C+12)*z) ≤ (N:ℝ)*((3*C+12)*z) :=
    mul_le_mul_of_nonneg_right hfit' (mul_nonneg (by linarith) (by linarith))
  have herr : (N:ℝ)*((3*C+12)*z)+64*(C+1)*N+40*N≤200*(C+1)*N*z := by
    have hh : (3*C+12)*z+64*(C+1)+40 ≤ 200*(C+1)*z := by
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hz)]
    nlinarith only [mul_le_mul_of_nonneg_left hh hN0]
  change ((N-k:ℕ):ℝ)*a-log Z≤200*(C+1)*N*z
  nlinarith only [mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right hround' ha,hZ,hbd,he,herr]

end
end Patience.Profile
