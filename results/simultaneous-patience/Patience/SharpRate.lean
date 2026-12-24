module
public import Patience.SharpLower
/-! # Exact conditional reduction of the sharp prescribed-rank comparison -/
@[expose] public section
namespace Patience
open Real Filter
noncomputable section

/-- The source's O_C(log²(2N)) statement, with exactly its two separate
outstanding number-theoretic/combinatorial inputs. Neither is an axiom.
In particular no input is a game-cost bound, an entry-size postulate or
the conclusion of this theorem. -/
theorem prescribed_rank_sharp_of_inputs (orders : Sharp.ShortOrders) (primitive : Sharp.PrimitiveInput)
    {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |log (P q k m n)-Upper.phi q (N-k)| ≤ K*(log (2*(N:ℝ)))^2 ∧
      |log (U q k N)-Upper.phi q (N-k)| ≤ K*(log (2*(N:ℝ)))^2 := by
  obtain ⟨D,X,hord⟩ := orders
  obtain ⟨E,hE,H,hprim⟩ := primitive
  let z := ⌈C⌉₊
  have hz : C≤z := Nat.le_ceil _
  let A : ℝ := 3*((Sharp.reserve z+D:ℕ):ℝ)*(C+2)+E*(C+1)+20
  let B : ℕ := Sharp.reserve z+D+X+H+z+5
  let S : ℝ := 3*(B:ℝ)*(C+1)
  let K := max A (max S 4)+1
  have ha : A≤K := by dsimp only [K]; linarith [le_max_left A (max S 4)]
  have hb : S≤K := by dsimp only [K]; linarith [(le_max_left S 4).trans (le_max_right A (max S 4))]
  have hk4 : 4≤K := by dsimp only [K]; linarith [(le_max_right S 4).trans (le_max_right A (max S 4))]
  refine ⟨K,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (2^128:ℕ)] with N hn q k m n heq hq hpoly hkp hkN
  have hNm := heq ▸ min_le_left m n
  have hNn := heq ▸ min_le_right m n
  have hN2 : 2≤N := (by decide : 2≤2^128).trans hn
  let _ : NeZero N := ⟨by omega⟩
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
  let d := N-(t+1)
  let L := log (2*(N:ℝ))
  let Z := min (P q (t+1) m n) (U q (t+1) N)
  have hnR : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hZ : (N:ℝ)≤Z := le_min (heq ▸ min_order_le_P_rect hq hkp (heq ▸ hkN)) (order_le_U hq hkp hkN)
  have hzpos := zero_lt_one.trans_le (hnR.trans hZ)
  obtain ⟨hL,hK,_,_,_,_⟩ := Sharp.log_controls (h:=N) hn hq (by omega) le_rfl hC.le hpoly
  change 1≤L at hL
  change (Profile.widthLog N:ℝ)≤3*L at hK
  have hlower : Upper.phi q d-log Z≤K*L^2 := by
    by_cases hbig : B*Profile.widthLog N≤d
    · have hpolyNat : q≤N^z := by
        have hh := hpoly.trans (Real.rpow_le_rpow_of_exponent_le hnR hz)
        rw [Real.rpow_natCast] at hh; exact_mod_cast hh
      have Hx := Sharp.large_rank_lower hE hC.le hord hprim hn hq hkN hNm hNn hpoly hz hpolyNat hbig
      change Upper.phi q d-log Z≤ A*L^2 at Hx
      exact Hx.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    · have hd' : (d:ℝ)≤(B:ℝ)*(Profile.widthLog N:ℝ) := by exact_mod_cast (le_of_not_ge hbig)
      have hlen := hd'.trans (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _))
      have hx := TourLimit.log_base_le hN2 (Nat.sub_le N (t+1)) hq hC.le hpoly
      change log ((q:ℝ)*sqrt d/2)≤(C+1)*L at hx
      have hup : Upper.phi q d≤S*L^2 := by
        unfold Upper.phi; dsimp only [S]
        nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) d),
          mul_le_mul_of_nonneg_right hlen (by positivity : 0≤(C+1)*L)]
      linarith only [hup,log_nonneg (hnR.trans hZ),mul_le_mul_of_nonneg_right hb (sq_nonneg L)]
  have hu := Upper.log_U_le_phi q t N hq hkN
  have hp := Upper.log_P_le_phi q t m n hq (heq ▸ hkN)
  rw [heq] at hp
  change log _≤Upper.phi q d+4*L at hp hu
  have hL2 : L≤L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0≤L)]
  have hU : 4*L≤K*L^2 := by linarith only [hL2,mul_le_mul_of_nonneg_right hk4 (sq_nonneg L)]
  have hP := Real.log_le_log hzpos (show Z≤P q (t+1) m n from min_le_left _ _)
  have hQ := Real.log_le_log hzpos (show Z≤U q (t+1) N from min_le_right _ _)
  change |log _-Upper.phi q d|≤K*L^2 ∧ |log _-Upper.phi q d|≤K*L^2
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [hlower,hP],by linarith only [hp,hU]⟩,
    ⟨by linarith only [hlower,hQ],by linarith only [hu,hU]⟩⟩
end
end Patience
