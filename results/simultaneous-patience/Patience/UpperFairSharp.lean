module
public import Patience.UpperFairLaw
public import Patience.SharpInputs

/-! # Conditional sharp fair error from the backward logarithmic Hadamard gap

Only the short-order literature premise is used. No simultaneous primitive
minor or random-matrix input occurs in this fair-game implication. -/
open Filter Real Patience.TourLimit
open scoped ENNReal Topology
namespace Patience.Fair

public theorem short_fair_orders (ho : Sharp.ShortOrders) :
    ∃ E : ℝ, 1≤E ∧ ∀ᶠ n : ℕ in atTop, ∃ r, Orders.Available r ∧ 4≤r ∧ r^2+3≤n ∧
      (r:ℝ)≤√(n:ℝ) ∧ √(n:ℝ)-r+1≤E*Real.log (2*n) := by
  obtain ⟨D,X,hord⟩ := ho
  refine ⟨4+3*D,by linarith [Nat.cast_nonneg (α:=ℝ) D],?_⟩
  have hinf := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  filter_upwards [eventually_ge_atTop 16,tendsto_room.eventually_ge_atTop X,
      tendsto_room.eventually_ge_atTop (2^128),tendsto_room.eventually_ge_atTop (2^(D+4)),
      (Real.tendsto_log_atTop.comp hinf).eventually_ge_atTop 1] with n hn hX hR hD hL
  let t := room n
  obtain ⟨r,ha,hr,hg⟩ := hord t hX
  obtain ⟨hp,hfit,hx,hy⟩ := room_bounds hn
  change t^2+t+3≤n at hfit
  change 2^(D+4)≤t at hD
  obtain ⟨_,_,hw,_,hw2⟩ := Profile.length_control t hR
  have hW : D+4≤Profile.widthLog t := by
    have hh := Nat.log_mono_right (b:=2) hD
    rw [Nat.log_pow (by decide)] at hh
    dsimp [Profile.widthLog]; omega
  have hwsq : Profile.widthLog t ^ 2 ≤ t := by exact_mod_cast hw2
  have h4 : 4≤r := by
    by_contra! hlow
    have hh : t≤3+D*Profile.widthLog t := by omega
    have hmul := Nat.mul_le_mul_right (Profile.widthLog t) hW
    nlinarith [Nat.zero_le (Profile.widthLog t)]
  have hfit' : r^2+3≤n := (Nat.add_le_add_right (Nat.pow_le_pow_left hr 2) 3).trans (by omega)
  have hrt : (r:ℝ)≤t := by exact_mod_cast hr
  have hx' : (t:ℝ)≤√(n:ℝ) := hx
  have hnn : (t:ℝ)≤2*n := by
    have hts : t≤n := (Nat.le_mul_of_pos_right t hp).trans (by simpa [pow_two] using (show t^2≤n by omega))
    have hts' : (t:ℝ)≤n := by exact_mod_cast hts
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hlog := Real.log_le_log (by exact_mod_cast hp : (0:ℝ)<t) hnn
  have hgap : (t:ℝ)-r≤(D:ℝ)*Profile.widthLog t := by
    have hh : (t:ℝ)≤r+D*Profile.widthLog t := by exact_mod_cast (show t≤r+D*Profile.widthLog t by omega)
    linarith
  have hgap' := hgap.trans (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) (by positivity))
  refine ⟨r,ha,h4,hfit',hrt.trans hx',?_⟩
  change (1:ℝ)≤Real.log (2*n) at hL
  change √(n:ℝ)≤(t:ℝ)+3 at hy
  nlinarith only [hgap',hy,hL]

public theorem fair_sharp_logarithmic_law (orders : Sharp.ShortOrders) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-fairMain q N| ≤ K*√(N:ℝ)*(Real.log (2*N))^2 ∧
      |Real.log (R q N).toReal-fairMain q N| ≤ K*√(N:ℝ)*(Real.log (2*N))^2 := by
  obtain ⟨E,hE,he⟩ := short_fair_orders orders
  let K := 2*E*(C+2)
  have hEp : 0<E := zero_lt_one.trans_le hE
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hinf := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  filter_upwards [he,eventually_ge_atTop 16,(Real.tendsto_log_atTop.comp hinf).eventually_ge_atTop 1] with N ho hn hL q hq hpoly
  obtain ⟨r,ha,h4,hfit,hr,hgap⟩ := ho
  let _ : NeZero N := ⟨by omega⟩
  let L := Real.log (2*(N:ℝ))
  let M := (C+2)*L
  have hL1 : 1≤L := hL
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hlogN : Real.log N≤L := Real.log_le_log hn0 (by linarith)
  have hM : 1≤M := by dsimp [M]; nlinarith [mul_pos hC hL0]
  have hbase : Real.log ((q:ℝ)*√(N:ℝ))≤M := by
    have hlq := Real.log_le_log (by exact_mod_cast hq : (0:ℝ)<q) hpoly
    rw [Real.log_rpow hn0] at hlq
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hn0).ne',Real.log_sqrt hn0.le]
    dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hlogN hC.le]
  obtain ⟨hf,hr'⟩ := fair_split_lower h4 ha hq hfit
  obtain ⟨hF,hR⟩ := fair_squared_lower h4 ha hq hfit
  obtain ⟨uF,uR⟩ := fair_root_envelope hq (by omega : 0<N)
  have hpos : 0<((q:ℝ)*r)^(r*(r-1)/2-1) := by positivity
  have bound (Z : ℝ) (hZ : 0<Z) (hz : ((q:ℝ)*r)^(r*(r-1)-3)≤Z^2)
      (hu : Z^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q) :
      |Real.log Z-fairMain q N|≤K*√(N:ℝ)*L^2 := by
    have loss := split_log_loss h4 hq hr hM hbase hZ hz
    have upper := upper_log_loss (by omega : 0<N) hq hZ hu
    rw [abs_le]
    constructor
    · have lo : fairMain q N-Real.log Z≤K*√(N:ℝ)*L^2 := by
        calc _ ≤ 2*√(N:ℝ)*(√(N:ℝ)-r+1)*M := loss
             _ ≤ 2*√(N:ℝ)*(E*L)*M := by gcongr
             _ = _ := by dsimp [M,K]; ring
      linarith
    · have hK : (2:ℝ)≤K := by dsimp [K]; nlinarith [mul_nonneg hEp.le hC.le]
      have hx : (1:ℝ)≤√(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1≤N))
      have hkx : 2≤K*√(N:ℝ) := hK.trans (le_mul_of_one_le_right (by linarith) hx)
      have hs : 2*L≤K*√(N:ℝ)*L^2 := mul_le_mul hkx (by nlinarith [mul_le_mul_of_nonneg_right hL1 hL0.le]) hL0.le (by linarith)
      linarith
  exact ⟨bound _ (hpos.trans_le hf) hF uF,bound _ (hpos.trans_le hr') hR uR⟩
end Patience.Fair
