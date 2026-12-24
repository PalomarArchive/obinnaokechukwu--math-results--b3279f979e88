module
public import Patience.ButsonMinorMomentHarperFarScale
public import Patience.ButsonMinorMomentHarperDyadicCover

/-! Weighted near-zero part of Harper's far pair pruning.
The actual dyadic rows and the global saddle loss are both retained. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The true reciprocal-index weight over the near-zero part of
a far pair is O(Ψ(X,y) log²(X) K^(-7/20)). The stated size
conditions are the exact checks on the chosen natural dyadic anchor. -/
theorem harperFar_weighted_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (T q a : ℕ) (K η : ℝ) (S : Finset ℕ),
        2≤K → K≤(X:ℝ)^((1:ℝ)/10) →
        (X:ℝ)^((97:ℝ)/100)≤T → (X:ℝ)/(2*y*K)≤T →
        (∀ m∈S, m∈friables X y ∧ T<m ∧ (m:ℝ)≤(X:ℝ)/K) →
        0<q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) → a.Coprime q →
        |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        (K*(log (X:ℝ))^12≤q ∨ K^2*y*(log (X:ℝ))^12/(X:ℝ)≤|η|) →
        (∑ m∈S,
          if ‖(((m:ℝ)*((a:ℝ)/(q:ℝ)+η)):UnitAddCircle)‖≤1/√K then (X:ℝ)/m else 0)
          ≤ C*((friables X y).card:ℝ)*(log (X:ℝ))^2*K^(-(7:ℝ)/20) := by
  classical
  obtain ⟨D,hD,hRow⟩ := harperFarRow_card_eventual hκ
  obtain ⟨A,hA,hScale⟩ := harperFar_dyadic_weight_eventual hκ
  obtain ⟨E,hE,hScalar⟩ := minorAPScalar_polylog (show 2≤κ by omega)
  let C := (2+1/log (2:ℝ))*(D*A*E)
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hκ0 : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκ0
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  filter_upwards [hRow,hScale,hScalar,ht.eventually_ge_atTop 1,
    saddleCutoff_admissible hκ0,smoothSaddle_eventually_lower_test hκ0 (by norm_num) hLow,
    eventually_ge_atTop (1:ℕ)] with X hRow hScale hScalar hlog hy hα hX
  dsimp only
  intro T q a K η S hK hKX hT hTL hS hq hqX ha hη hfar
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let L := log (X:ℝ)
  let Ψ : ℝ := (friables X y).card
  let B := (X:ℝ)/K
  let J := ⌊log (2*y)/log 2⌋₊+1
  let I := (range J).filter (fun j : ℕ => ((2^j*T:ℕ):ℝ)≤B)
  let P (m : ℕ) := ‖(((m:ℝ)*((a:ℝ)/(q:ℝ)+η)):UnitAddCircle)‖≤1/√K
  let f (m : ℕ) : ℝ := if P m then (X:ℝ)/m else 0
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hK0 : 0<K := by linarith
  have hf (m : ℕ) : 0≤f m := by dsimp [f]; split_ifs <;> positivity
  have hT0 : 0<T := by
    have hh := (rpow_pos_of_pos hX0 _).trans_le hT
    exact_mod_cast hh
  have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
  have hY : 1≤2*y := by dsimp [y]; linarith [hy.1]
  have hTL' : B≤(T:ℝ)*(2*y) := by
    apply (div_le_iff₀ hK0).2
    have hh := (div_le_iff₀ (show 0<2*y*K by positivity)).1 hTL
    linarith only [hh]
  have hCover := harperDyadicRow_cover_le hT0 hY (B:=B)
    (fun m hm => ⟨(hS m hm).1,(hS m hm).2.1,(hS m hm).2.2.trans hTL',(hS m hm).2.2⟩)
    f hf
  have hPsi : 0≤Ψ := by dsimp [Ψ]; positivity
  have hyα : y^(1-α)≤E*L := by
    simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,one_rpow,
      zero_add,mul_one,L,y,α] using hScalar 1
  let W := (D*A*E)*Ψ*L*K^(-(7:ℝ)/20)
  have hW : 0≤W := by dsimp [W]; positivity
  have hRow' (j : ℕ) (hj : j∈I) : (∑ m∈momentFriableRow (2^j*T) y,f m)≤W := by
    let M : ℕ := 2^j*T
    have hMT : T≤M := by
      dsimp [M]
      exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (by norm_num))
    have hM0 : 0<M := hT0.trans_le hMT
    have hM0' : (0:ℝ)<M := by exact_mod_cast hM0
    have hMT' : (T:ℝ)≤M := by exact_mod_cast hMT
    have hMB : (M:ℝ)≤B := (mem_filter.mp hj).2
    have hMX : 2*M≤X := by
      have hh := (le_div_iff₀ hK0).1 hMB
      have ht0 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg M : (0:ℝ)≤M)
      exact_mod_cast (show (2:ℝ)*M≤X from by nlinarith only [hh,ht0])
    have hMlow := hT.trans hMT'
    have hML := hTL.trans hMT'
    have hcard := hRow M q a K η hMlow hMX hML (by linarith) hKX hq hqX ha hη hfar
    have hscale := hScale M K hM0 hMX hK0 hML
    have hWeighted :
        (∑ m∈momentFriableRow M y,f m)≤(X:ℝ)/M*((((momentFriableRow M y).filter P).card:ℕ):ℝ) := by
      dsimp only [f]
      rw [←sum_filter]
      calc
        _ ≤ ∑ _m∈(momentFriableRow M y).filter P, (X:ℝ)/M := by
          apply sum_le_sum
          intro m hm
          have hMm : M<m := (mem_filter.mp (mem_filter.mp hm).1).2
          exact div_le_div_of_nonneg_left hX0.le hM0' (by exact_mod_cast hMm.le)
        _ = _ := by simp [nsmul_eq_mul,mul_comm]
    refine hWeighted.trans ?_
    have hh := mul_le_mul_of_nonneg_left hcard (by positivity : 0≤(X:ℝ)/M)
    have hPow : K^(1-α)*K^(-(2:ℝ)/5)≤K^(-(7:ℝ)/20) := by
      rw [←rpow_add hK0]
      exact rpow_le_rpow_of_exponent_le (by linarith)
        (by dsimp [α,y]; linarith)
    calc
      _ ≤ (X:ℝ)/M*(D*((friables (2*M) y).card:ℝ)*K^(-(2:ℝ)/5)) := hh
      _ = (D*K^(-(2:ℝ)/5))*((X:ℝ)/M*((friables (2*M) y).card:ℝ)) := by ring
      _ ≤ (D*K^(-(2:ℝ)/5))*(A*Ψ*y^(1-α)*K^(1-α)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (D*A*Ψ)*y^(1-α)*(K^(1-α)*K^(-(2:ℝ)/5)) := by ring
      _ ≤ (D*A*Ψ)*(E*L)*K^(-(7:ℝ)/20) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hyα (by positivity))
          hPow (by positivity) (by positivity)
      _ = W := by dsimp [W]; ring
  have hJ : (J:ℝ)≤(2+1/log (2:ℝ))*L := by
    have hflo := Nat.floor_le (div_nonneg (log_nonneg hY) hlog2.le)
    have hJ' : (J:ℝ)≤log (2*y)/log 2+1 := by
      dsimp [J]
      exact_mod_cast add_le_add_left hflo (1:ℝ)
    have hlY := log_le_log (show 0<2*y by positivity)
      (mul_le_mul_of_nonneg_left hy.2 (by norm_num : (0:ℝ)≤2))
    rw [log_mul (by norm_num) hX0.ne'] at hlY
    have hh := div_le_div_of_nonneg_right hlY hlog2.le
    rw [add_div,div_self hlog2.ne'] at hh
    change 1≤L at hlog
    change (J:ℝ)≤(2+1/log (2:ℝ))*L
    calc
      _ ≤ (1+L/log 2)+1 := hJ'.trans (add_le_add_left hh 1)
      _ = 2+(1/log (2:ℝ))*L := by ring
      _ ≤ 2*L+(1/log (2:ℝ))*L := by linarith only [hlog]
      _ = _ := by ring
  refine hCover.trans ?_
  calc
    _ ≤ ∑ _j∈I,W := sum_le_sum hRow'
    _ ≤ (J:ℝ)*W := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast ((card_filter_le _ _).trans_eq (card_range J))) hW
    _ ≤ ((2+1/log (2:ℝ))*L)*W := mul_le_mul_of_nonneg_right hJ hW
    _ = _ := by dsimp [W,C,L,Ψ]; ring

end
end Patience.Sharp
