module
public import Patience.EqualizerVotingFinite
public import Patience.EqualizerApplicationLog
public import Patience.SharpLower
/-! # Square-logarithmic voting precision from the two named sharp inputs -/
open Matrix Real Filter
open scoped Matrix BigOperators Topology
namespace Patience.Voting

/-- Conditional exactly on the short Hadamard-order and primitive-minor inputs.
W is the actual maximum over certified rules at this exact order, not a bound
on the mass of an arbitrary real game strategy. -/
public theorem sharp_logarithmic_law (orders : Sharp.ShortOrders) (primitive : Sharp.PrimitiveInput) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, |log (W N:ℝ)-Upper.phi 1 N|≤C*(log (2*(N:ℝ)))^2 := by
  obtain ⟨D,X,hord⟩ := orders
  obtain ⟨E,hE,H,hprim⟩ := primitive
  let R := Sharp.reserve 0+D
  let B := Sharp.reserve 0+D+X+H+0+5
  let C := 6*(R:ℝ)+E+4
  have hC4 : 4≤C := by dsimp [C]; linarith [Nat.cast_nonneg (α:=ℝ) R]
  refine ⟨C,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (2^128:ℕ),eventually_ge_atTop (B^2)] with N hn hB
  let L := log (2*(N:ℝ))
  have hn2 : 2≤N := (by decide : 2≤2^128).trans hn
  have K2 : Profile.widthLog N^2 ≤ N := by exact_mod_cast (Profile.length_control N hn).2.2.2.2
  have fit : B*Profile.widthLog N≤N := by
    by_cases hx : Profile.widthLog N≤B
    · exact (Nat.mul_le_mul_left B hx).trans (by simpa [pow_two] using hB)
    · exact (Nat.mul_le_mul_right (Profile.widthLog N) (le_of_not_ge hx)).trans (by simpa [pow_two] using K2)
  obtain ⟨h,ha,hp,hH,hhN,_,hgap,room⟩ := Sharp.select_order (z:=0) (d:=N) (q:=1) hord hn le_rfl (by simp) fit
  obtain ⟨M,s,hs,hg,hlarge,hgrid,_,hm⟩ := hprim h 1 hH hp ha (by decide) (by simp)
  have hroom : h+1+66*(5+84*(Nat.log 2 h+1))+Profile.allowance N≤N := by simpa using room
  obtain ⟨hw,hraw⟩ := voting_from_minor hn hp hroom M s hs hg hlarge (by simpa using hgrid) hm
  simp only [Nat.cast_one,mul_one] at hraw
  have hx := Sharp.log_controls (N:=N) (q:=1) (C:=0) hn (by decide) hp hhN le_rfl (by simp)
  obtain ⟨hL,hK,hl0,hl,_,_⟩ := hx
  change 1≤L at hL
  change (Profile.widthLog N:ℝ)≤3*L at hK
  change log (2*(h:ℝ))≤L at hl
  have hl2 := pow_le_pow_left₀ hl0 hl 2
  have inc := Sharp.phi_increment (q:=1) (C:=0) hn2 le_rfl hp hhN le_rfl (by decide) (by simp)
  simp only [Nat.cast_one] at inc
  change Upper.phi 1 N-Upper.phi 1 h ≤ ((N-h:ℕ):ℝ)*((0+1)*L+1) at inc
  simp only [zero_add,one_mul] at inc
  have dg : ((N-h:ℕ):ℝ)≤(R:ℝ)*(Profile.widthLog N:ℝ) := by exact_mod_cast hgap
  have gap := dg.trans (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α:=ℝ) R))
  have step := mul_le_mul gap (by linarith : L+1≤2*L) (by linarith) (by positivity)
  have hpos : 0<(W N:ℝ) := by exact_mod_cast hw
  have bound := (log_le_log hpos (W_upper N)).trans (binary_height_log (by omega))
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hln : log (N:ℝ)≤L := log_le_log hn0 (by linarith)
  have hsq : L≤L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0≤L)]
  change |log (W N:ℝ)-Upper.phi 1 N|≤C*L^2
  rw [abs_le]
  constructor
  · dsimp only [C]
    nlinarith only [hraw,inc,step,mul_le_mul_of_nonneg_left hl2 hE,sq_nonneg L]
  · nlinarith only [hsq,hL,hln,bound,mul_le_mul_of_nonneg_right hC4 (sq_nonneg L)]
end Patience.Voting
