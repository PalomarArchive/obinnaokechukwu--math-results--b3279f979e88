module
public import Patience.ButsonMinorMomentFouvryGroup

/-! Conversion of the actual dyadic rational shell estimate to the
four natural source scales in Fouvry–Tenenbaum (9.4). -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- A nonempty source shell has rectangular scale O(X/p), and its
reciprocal dimensions are controlled by p/T and Tp/X. -/
theorem fouvryRationalShell_source_scale {X p B a q : ℕ} (hp : 0<p) (hB : 0<B)
    (hq : 0<q) (ha : a.Coprime q) (y : ℝ) {T : ℝ}
    (hBT : (B:ℝ)≤T) (hTBp : T<((2*B*p:ℕ):ℝ)) (hBpX : B*p≤X) :
    let D := fouvryReducedDenominator p q
    fouvryRationalShell X p B B a q y T ≤
      (1+2*∑ j∈Icc 1 X, 1/(j:ℝ))*(2*(X:ℝ)/p)*
        Real.sqrt (1/(D:ℝ)+2*p/T+T*p/X+D*p/X) := by
  let H := X/(B*p)+1
  let D := fouvryReducedDenominator p q
  let C (Z : ℕ) : ℝ := 1+2*∑ j∈Ico 1 Z, 1/(j:ℝ)
  have hb : (0:ℝ)<B := by exact_mod_cast hB
  have hpp : (0:ℝ)<p := by exact_mod_cast hp
  have ht : 0<T := hb.trans_le hBT
  have hx : (0:ℝ)<X := by exact_mod_cast (Nat.mul_pos hB hp).trans_le hBpX
  have hd : (0:ℝ)<D := by exact_mod_cast fouvryReducedDenominator_pos (p:=p) hq
  have hh : (0:ℝ)<H := by exact_mod_cast (show 0<H from Nat.succ_pos _)
  have hBp : (B:ℝ)*p≤X := by exact_mod_cast hBpX
  have hLow : (X:ℝ)/((B:ℝ)*p)≤H := by
    apply (div_le_iff₀ (by positivity)).2
    have hnum : (X:ℝ)<((B:ℝ)*p)*H := by exact_mod_cast Nat.lt_mul_div_succ X (Nat.mul_pos hB hp)
    nlinarith
  have hUpper : (H:ℝ)≤2*((X:ℝ)/((B:ℝ)*p)) := by
    have hdiv : ((X/(B*p):ℕ):ℝ)≤(X:ℝ)/((B:ℝ)*p) := by
      apply (le_div_iff₀ (by positivity)).2
      exact_mod_cast Nat.div_mul_le_self X (B*p)
    have hone : 1≤(X:ℝ)/((B:ℝ)*p) := (le_div_iff₀ (by positivity)).2 (by simpa using hBp)
    simpa only [H,Nat.cast_add,Nat.cast_one,two_mul] using add_le_add hdiv hone
  have hRect : (B:ℝ)*H≤2*(X:ℝ)/p := by
    refine (mul_le_mul_of_nonneg_left hUpper hb.le).trans_eq ?_
    field_simp
  have h₁ : 1/(B:ℝ)≤2*p/T := by
    apply (div_le_div_iff₀ hb ht).mpr
    have htbp : T<(2:ℝ)*B*p := by exact_mod_cast hTBp
    nlinarith
  have h₃ : (X:ℝ)≤((B:ℝ)*p)*H := (div_le_iff₀ (by positivity)).mp hLow |>.trans_eq (mul_comm _ _)
  have h₂ : 1/(H:ℝ)≤T*p/X := by
    apply (div_le_div_iff₀ hh hx).mpr
    have hv : (B:ℝ)*p*H≤T*p*H := by gcongr
    simpa using h₃.trans hv
  have h₄ : (D:ℝ)/((B:ℝ)*H)≤D*p/X := by
    apply (div_le_div_iff₀ (by positivity) hx).mpr
    nlinarith [mul_le_mul_of_nonneg_left h₃ hd.le]
  have hH : H≤X+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have hC : C H≤1+2*∑ j∈Icc 1 X, 1/(j:ℝ) := by
    dsimp [C]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => by positivity)
    intro j hj
    obtain ⟨hjl,hjh⟩ := mem_Ico.mp hj
    exact mem_Icc.mpr ⟨hjl,by omega⟩
  have hf := fouvryRationalShell_le (X:=X) hp hB hB hq ha y T
  change _ ≤ (1+2*∑ j∈Icc 1 X, 1/(j:ℝ))*(2*(X:ℝ)/p)*
        Real.sqrt (1/(D:ℝ)+2*p/T+T*p/X+D*p/X)
  refine hf.trans ?_
  change C H*((B:ℝ)*H)*Real.sqrt _ ≤ _
  have hs : 1/(D:ℝ)+1/(B:ℝ)+1/(H:ℝ)+D/((B:ℝ)*H) ≤
      1/(D:ℝ)+2*p/T+T*p/X+D*p/X := add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₄
  exact mul_le_mul
    (mul_le_mul hC hRect (by positivity) (by positivity))
    (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (by positivity)

end
end Patience.Sharp
