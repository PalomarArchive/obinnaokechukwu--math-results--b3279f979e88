module
public import Patience.BiasExtremum
public import Patience.SharpExternal
public import Patience.EqualizerApplicationLog

/-! # The sharp logarithmic law for nonzero bias of square grid games -/
open Matrix Real Filter
open scoped BigOperators Topology
namespace Patience.Bias
open Conversion
noncomputable section

private theorem height_log_bound {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    log (Upper.heightBound q n) ≤ Upper.phi q n + log n/2+2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hscale : 1+(n:ℝ)*(q:ℝ)^2/4 ≤ (q:ℝ)^2*(1+(n:ℝ)*1^2/4) := by
    nlinarith only [one_le_pow₀ hq1 (n:=2)]
  have hheight : Upper.heightBound q n ≤ (q:ℝ)^n * Upper.heightBound 1 n := by
    unfold Upper.heightBound
    calc
      _ ≤ √(n:ℝ) * (√((q:ℝ)^2*(1+(n:ℝ)*1^2/4)))^n := by
        gcongr
      _ = _ := by
        rw [sqrt_mul (by positivity),sqrt_sq hq'.le,mul_pow]
        ring
  have hup := log_le_log (by unfold Upper.heightBound; positivity) hheight
  have hb : 0 < Upper.heightBound 1 n := by unfold Upper.heightBound; positivity
  rw [log_mul (by positivity) hb.ne',log_pow] at hup
  have hphi : Upper.phi q n = (n:ℝ)*log q + Upper.phi 1 n := by
    unfold Upper.phi
    rw [one_mul,show (q:ℝ)*√(n:ℝ)/2=(q:ℝ)*(√(n:ℝ)/2) by ring,
      log_mul hq'.ne' (by positivity)]
    ring
  linarith only [hup,hphi,binary_height_log hn]

/-- The original §5 conversion retains the large minor in the normalizing
mass, and its exact signed midpoint relation bounds the actual least bias. -/
private theorem delta_from_minor {h q N : ℕ} (hn : 2^128≤N) (hh : 0<h) (hq : 0<q)
    (hfit : h+1+66*(5+84*(Nat.log 2 (h*q)+1))+Profile.allowance N ≤ N)
    {V : ℝ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1)))
    (hs : s.card≤65) (hp : Finset.univ.gcd (Primitive.minor B)=1)
    (hb : ∀ j∈s, ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20)
    (hg : ∀ j∉s, ∀ i, 0≤B i j ∧ B i j≤(q:ℤ))
    (hv : V≤log |((B.submatrix id Fin.castSucc).det:ℝ)|) :
    V ≤ log ((Delta q N)⁻¹) := by
  classical
  obtain ⟨I,fi,di,A,a,b,hcard,hu,hgrid,hmax,hpos,hbig⟩ :=
    Sharp.amplifier_of_primitive hh hq V B s hs hp hb hg hv
  let p := Profile.room N-Fintype.card I
  let J := I ⊕ Fin p
  obtain ⟨_,_,he,hsize,_⟩ := Profile.pack N hn
  have hr : Profile.room N=N-Profile.allowance N := rfl
  have hroom : Profile.copies N*Profile.blockSize N+Profile.slack N=Profile.room N := by omega
  rw [hroom] at he hsize
  have hcardp : Fintype.card J=Profile.room N := by
    simp only [J,Fintype.card_sum,Fintype.card_fin,p]; omega
  have hN : Fintype.card (Actions J (Profile.guard N))=N := by
    rw [card_actions,hcardp]; unfold Profile.allowance at he; omega
  obtain ⟨_,_,_,_,G,X,Y,L,_,_,hg',hm,_,_,hsad,_⟩ :=
    inverse_to_game q (Profile.guard N) hq (hcardp ▸ hsize)
      (padIdentity A p) (padIdentity_unit hu p) (padIdentity_grid q hq A hgrid p)
      (.inl a) (.inl b) (padIdentity_max hu a b hmax p)
  rw [padIdentity_inv hu] at hm
  change |(realMatrix A⁻¹) a b| ≤ L at hm
  have hL := hpos.trans_le hm
  let e := (Fintype.equivFinOfCardEq hN).symm
  let v := ((q:ℝ)+L⁻¹)/2
  have hmid : 2*v-(q:ℝ)=L⁻¹ := by dsimp [v]; ring
  have hsg := (hsad (normalizeMass X) (normalizeMass Y) v).2 ⟨rfl,rfl,hmid⟩
  have hsg' := (saddleAt_submatrix_equiv e e G (normalizeMass X) (normalizeMass Y) v).2 hsg
  exact hbig.trans (log_le_log hpos (hm.trans (mass_le_Delta_inv
    (fun i j => hg' (e i) (e j)) hsg' hL hmid hq (by omega))))

/-- The manuscript's `O_C(log²(2n))` error, uniform on the polynomial grids.
The short-order input is separate; the primitive-matrix input is proved. -/
public theorem Delta_sharp_of_short_orders (orders : Sharp.ShortOrders) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log ((Delta q N)⁻¹)-Upper.phi q N|≤K*(log (2*(N:ℝ)))^2 := by
  obtain ⟨D,X,hord⟩ := orders
  obtain ⟨E,hE,H,hprim⟩ := Primitive.primitive_input
  let z := ⌈C⌉₊
  let R := Sharp.reserve z+D
  let B := Sharp.reserve z+D+X+H+z+5
  let K : ℝ := 3*(R:ℝ)*(C+2)+E*(C+1)+4
  have hK4 : 4≤K := by
    have h1 : 0≤(3:ℝ)*(R:ℝ)*(C+2) := by positivity
    have h2 : 0≤E*(C+1) := by positivity
    dsimp [K]; linarith
  refine ⟨K,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (2^128:ℕ),eventually_ge_atTop (B^2)] with N hn hB q hq hpoly
  let L := log (2*(N:ℝ))
  have hn2 : 2≤N := (by decide : 2≤2^128).trans hn
  have hnP : 0<N := by omega
  have hnR : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hz : C≤z := Nat.le_ceil _
  have hpolyNat : q≤N^z := by
    have hx := hpoly.trans (rpow_le_rpow_of_exponent_le hnR hz)
    rw [rpow_natCast] at hx; exact_mod_cast hx
  have K2 : Profile.widthLog N^2 ≤ N := by exact_mod_cast (Profile.length_control N hn).2.2.2.2
  have hfit : B*Profile.widthLog N≤N := by
    by_cases hx : Profile.widthLog N≤B
    · exact (Nat.mul_le_mul_left B hx).trans (by simpa [pow_two] using hB)
    · exact (Nat.mul_le_mul_right (Profile.widthLog N) (le_of_not_ge hx)).trans (by simpa [pow_two] using K2)
  obtain ⟨h,ha,hp,hH,hhN,hzh,hgap,room⟩ := Sharp.select_order (H:=H) (z:=z) (d:=N)
    hord hn le_rfl hpolyNat hfit
  have hNp : 0<(N:ℝ) := by exact_mod_cast hnP
  have hqp : 0<(q:ℝ) := by exact_mod_cast hq
  obtain ⟨hL,hW,_,hl,hlq0,hlq⟩ := Sharp.log_controls hn hq hp hhN hC.le hpoly
  change 1≤L at hL
  change (Profile.widthLog N:ℝ)≤3*L at hW
  change log (2*(h:ℝ))≤L at hl
  change log (2*(h:ℝ)*q)≤(C+1)*L at hlq
  have hlogq := log_le_log hqp hpoly
  rw [log_rpow hNp] at hlogq
  have hzlog : log (q:ℝ)≤h := by
    have hLnK := (Profile.length_control N hn).2.1
    have hz' : (z:ℝ)*(Profile.widthLog N:ℝ)≤h := by exact_mod_cast hzh
    exact hlogq.trans ((mul_le_mul hz hLnK (log_nonneg hnR) (by positivity)).trans hz')
  obtain ⟨M,s,hs,hg,hlarge,hgrid,_,hm⟩ := hprim h q hH hp ha hq hzlog
  have hraw := delta_from_minor hn hp hq room M s hs hg hlarge hgrid hm
  have inc := Sharp.phi_increment hn2 hC.le hp hhN le_rfl hq hpoly
  change Upper.phi q N-Upper.phi q h ≤ ((N-h:ℕ):ℝ)*((C+1)*L+1) at inc
  have dg : ((N-h:ℕ):ℝ)≤(R:ℝ)*(Profile.widthLog N:ℝ) := by exact_mod_cast hgap
  have gap := dg.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α:=ℝ) R))
  have hstep : ((N-h:ℕ):ℝ)*((C+1)*L+1)≤(R:ℝ)*(3*L)*((C+2)*L) :=
    mul_le_mul gap (by linarith) (by positivity) (by positivity)
  have hprod := mul_le_mul hl hlq hlq0 (by linarith : 0≤L)
  have hbound := (log_le_log (inv_pos.mpr (Delta_pos hq hnP)) (Delta_inv_le_height hq hnP)).trans
    (height_log_bound hq hnP)
  have hln := log_le_log hNp (show (N:ℝ)≤2*N by linarith)
  have hsq : L≤L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0≤L)]
  change |log ((Delta q N)⁻¹)-Upper.phi q N|≤K*L^2
  rw [abs_le]
  constructor
  · dsimp only [K]
    nlinarith only [hraw,inc,hstep,mul_le_mul_of_nonneg_left hprod hE,sq_nonneg L]
  · nlinarith only [hbound,hln,hsq,hL,mul_le_mul_of_nonneg_right hK4 (sq_nonneg L)]

/-- Equivalently, only the existing external friable-summands proposition is
needed for the sharp comparison. No such premise enters the root limit. -/
public theorem Delta_sharp_of_ternary (h : Sharp.TernaryFriable) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |log ((Delta q N)⁻¹)-Upper.phi q N|≤K*(log (2*(N:ℝ)))^2 :=
  Delta_sharp_of_short_orders (Sharp.short_orders_of_ternary h) hC
end
end Patience.Bias
