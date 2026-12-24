module
public import Patience.ButsonMinorMomentHarperResidueWeight

/-! Exact shifted interval and centered residue geometry in
Harper Proposition 4, equation (4.3). -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The source balanced residue index is always within a real half-width. -/
theorem harperBmod_abs_le_half (j : ℤ) {K : ℕ} (hK : 0<K) :
    |(j.bmod K:ℝ)|≤(K:ℝ)/2 := by
  have hlo := Int.le_bmod (x:=j) hK
  have hhi := Int.bmod_lt (x:=j) hK
  have hlo' : -(K:ℤ)≤2*(j.bmod K) := by omega
  have hhi' : 2*(j.bmod K)≤(K:ℤ) := by omega
  rw [abs_le]
  constructor
  · have h : -(K:ℝ)≤2*(j.bmod K:ℝ) := by exact_mod_cast hlo'
    linarith
  · have h : 2*(j.bmod K:ℝ)≤(K:ℝ) := by exact_mod_cast hhi'
    linarith

/-- Exact cell and balanced-residue decomposition of the source
phase for positive η. The error ε lies within 3/(4q). -/
theorem harperFarBin_phase {q K a m j : ℕ} (hq : 0<q) (hK : 4≤K)
    {η : ℝ} (hη : 0<η)
    (hj : j=⌊(q:ℝ)*(K:ℝ)*η*(m:ℝ)⌋₊) :
    let k : ℤ := (j:ℤ).bmod K
    let b : ℤ := (j:ℤ).bdiv K
    let Z : ℝ := 1/((q:ℝ)*(K:ℝ)*η)
    let ε : ℝ := (m:ℝ)*η-(b:ℝ)/(q:ℝ)
    (j:ℝ)*Z≤m ∧ (m:ℝ)<((j:ℝ)+1)*Z ∧
    (m:ℝ)*((a:ℝ)/q+η)=((((a:ℤ)*(m:ℤ)+b):ℤ):ℝ)/(q:ℝ)+ε ∧
    |ε|≤3/(4*(q:ℝ)) ∧
    ((2:ℝ)≤|(k:ℝ)| → |(k:ℝ)|/(2*(q:ℝ)*(K:ℝ))≤|ε|) := by
  dsimp only
  let k : ℤ := (j:ℤ).bmod K
  let b : ℤ := (j:ℤ).bdiv K
  let Z : ℝ := 1/((q:ℝ)*(K:ℝ)*η)
  let e : ℝ := (m:ℝ)*η-(b:ℝ)/(q:ℝ)
  let s := (q:ℝ)*(K:ℝ)*η*(m:ℝ)
  let r := s-(j:ℝ)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hK4 : (4:ℝ)≤K := by exact_mod_cast hK
  have hK0 : (0:ℝ)<K := by linarith
  have hs : 0≤s := by dsimp [s]; positivity
  have hLo : (j:ℝ)≤s := hj ▸ Nat.floor_le hs
  have hHi : s<(j:ℝ)+1 := hj ▸ Nat.lt_floor_add_one s
  have hr0 : 0≤r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; linarith
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hk : |(k:ℝ)|≤(K:ℝ)/2 := harperBmod_abs_le_half j (by omega)
  have hkb : (k:ℝ)+(K:ℝ)*(b:ℝ)=j := by exact_mod_cast Int.bmod_add_bdiv (j:ℤ) K
  have he : e=((k:ℝ)+r)/((q:ℝ)*(K:ℝ)) := by
    dsimp [e,r,s]
    rw [←hkb]
    field_simp
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (j:ℝ)*Z≤m
    dsimp [Z]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0<(q:ℝ)*(K:ℝ)*η)).2
    exact hLo.trans_eq (by dsimp [s]; ring)
  · change (m:ℝ)<((j:ℝ)+1)*Z
    dsimp [Z]
    rw [mul_one_div]
    apply (lt_div_iff₀ (by positivity : 0<(q:ℝ)*(K:ℝ)*η)).2
    exact lt_of_eq_of_lt (by dsimp [s]; ring) hHi
  · change (m:ℝ)*((a:ℝ)/q+η)=((((a:ℤ)*(m:ℤ)+b):ℤ):ℝ)/(q:ℝ)+e
    dsimp [e]
    push_cast
    ring
  · change |e|≤_
    rw [he,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤(q:ℝ)*(K:ℝ))]
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(q:ℝ)*(K:ℝ)) (by positivity : (0:ℝ)<4*q)).2
    have hh := abs_add_le (k:ℝ) r
    rw [abs_of_nonneg hr0] at hh
    have hh' := mul_le_mul_of_nonneg_right (show 4*|(k:ℝ)+r|≤3*(K:ℝ) by linarith) hq0.le
    nlinarith only [hh']
  · intro hh
    change (2:ℝ)≤|(k:ℝ)| at hh
    change |(k:ℝ)|/(2*(q:ℝ)*(K:ℝ))≤|e|
    rw [he,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤(q:ℝ)*(K:ℝ))]
    have ha := abs_sub_le ((k:ℝ)+r) 0 r
    rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg,abs_of_nonneg hr0] at ha
    rw [show |(k:ℝ)|/(2*(q:ℝ)*(K:ℝ))=(|(k:ℝ)|/2)/((q:ℝ)*(K:ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The quotient norm of a perturbation within 3/4 of one period
can only lose a factor three from its true real absolute value. -/
theorem harperFarBin_small_phase_norm_lower {e : ℝ} (he : |e|≤3/4) :
    |e|/3≤‖(e:UnitAddCircle)‖ := by
  have hnorm : ‖(e:UnitAddCircle)‖=‖((|e|:ℝ):UnitAddCircle)‖ := by
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,AddCircle.coe_neg,norm_neg]
  rw [hnorm]
  by_cases hh : |e|≤1/2
  · rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 (by
      rwa [abs_abs,abs_one])]
    rw [abs_abs]
    linarith [abs_nonneg e]
  · have h1 : abs (|e|-1)≤|(1:ℝ)|/2 := by rw [abs_one,abs_le]; constructor <;> linarith
    have hCircle : ((|e|:ℝ):UnitAddCircle)=((|e|-1:ℝ):UnitAddCircle) := by
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    have he' : |e|-1≤0 := by linarith
    rw [hCircle,(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 h1,abs_of_nonpos he']
    linarith

end
end Patience.Sharp
