module
public import Patience.ButsonMajorHarperPositiveSide
public import Patience.ButsonMajorHarperPositiveSelection

/-! # Apply MV11.1 to the actual selected positive-shift rectangle -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Set
noncomputable section

private theorem harper_abs_lipschitz (x y : ℝ) : abs (abs x-abs y)≤abs (x-y) := by
  apply abs_le.mpr
  have h := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h
  exact ⟨by linarith,abs_sub_abs_le_abs_sub x y⟩

/-- Both logarithmic-derivative side bounds follow from actual finite
zero separation. A uniform numeric envelope O(log²) / O(T log²)
now needs only the checked near/full cardinal bounds to be inserted. -/
theorem smoothHarperPositive_selected_sides :
    ∃ C D c : ℝ, 0<C ∧ 0<D ∧ 0<c ∧
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ≠1 →
    ∀ τ T : ℝ, 1≤T → ∀ a : ℝ, 1<a → a≤2 →
    ∃ S : Finset ℂ,
      (∀ w, w∈S ↔ w.re∈Set.Icc (2/3) 1 ∧ w.im∈Set.Icc (-(T+2)) (T+2) ∧
        χ.LFunction (w+(τ:ℂ)*I)=0) ∧
      let Snear := S.filter (fun w => abs w.im ∈ Set.Icc (T-1) (T+2))
      let F := C*Real.log ((m:ℝ)*(|τ|+T+5))
      let G := D*Real.log (16*((m:ℝ)+1)*(|τ|+T+5)/c)
      let Bh := F+G/(1/(3*((Snear.card:ℝ)+2)))
      let Bl := F+G/((1/12)/(3*((S.card:ℝ)+2)))
      ∃ H l : ℝ, H∈Set.Ioo T (T+1) ∧ l∈Set.Ioo (5/6) (11/12) ∧
        (∀ w : ℂ, w.re∈Set.Icc l a → w.im∈Set.Icc (-H) H →
          χ.LFunction (w+(τ:ℂ)*I)=0 →
          w.re∈Set.Ioo l a ∧ w.im∈Set.Ioo (-H) H) ∧
        (∀ v : ℝ, abs v=H → ∀ σ∈Set.Icc l a,
          ‖logDeriv χ.LFunction ((σ:ℂ)+(v:ℂ)*I+(τ:ℂ)*I)‖≤Bh) ∧
        (∀ t∈Set.Icc (-H) H,
          ‖logDeriv χ.LFunction ((l:ℂ)+(t:ℂ)*I+(τ:ℂ)*I)‖≤Bl) := by
  obtain ⟨C,D,c,hC,hD,hc,hDeriv⟩ := smoothHarper_logDeriv_le_of_separation
  refine ⟨C,D,c,hC,hD,hc,?_⟩
  intro m _ χ hχ τ T hT a ha ha'
  obtain ⟨S,hS,H,l,hH,hl,eH,el⟩ :=
    smoothHarperPositive_edges_separated χ hχ τ T
  let Snear := S.filter (fun w => abs w.im ∈ Set.Icc (T-1) (T+2))
  let dh := 1/(3*((Snear.card:ℝ)+2))
  let dl := (1/12)/(3*((S.card:ℝ)+2))
  have hH₀ : 0<H := by linarith [hH.1]
  have hH₁ : H<T+1 := hH.2
  have hlA : l<a := by linarith [hl.2]
  have hdh : 0<dh := by unfold dh; positivity
  have hdl : 0<dl := by unfold dl; positivity
  have hm : (1:ℝ)≤m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm₀ : (0:ℝ)<m := zero_lt_one.trans_le hm
  have hN (w : ℂ) (hw₁ : (2/3:ℝ)≤w.re) (hw₂ : w.re<1) (hwI : |w.im|≤T+2)
      (hwZ : χ.LFunction (w+(τ:ℂ)*I)=0) : w∈S :=
    (hS w).mpr ⟨⟨hw₁,hw₂.le⟩,abs_le.mp hwI,hwZ⟩
  have hNZ (w : ℂ) (hz : χ.LFunction (w+(τ:ℂ)*I)=0) : w.re<1 := by
    by_contra! H'
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
      (show 1≤(w+(τ:ℂ)*I).re by simpa [Complex.mul_re] using H') hz
  have hNear (v : ℝ) (hv : abs v=H) (w : ℂ) (hw₁ : (2/3:ℝ)≤w.re)
      (hw₂ : w.re<1) (hwI : |w.im-v|≤1) (hwZ : χ.LFunction (w+(τ:ℂ)*I)=0) :
      w∈Snear := by
    have hu := harper_abs_lipschitz w.im v
    rw [hv] at hu
    have hv₁ := abs_le.mp (hu.trans hwI)
    have hU : |w.im|≤T+2 := by linarith [hv₁.2]
    have hL : T-1≤|w.im| := by linarith [hv₁.1,hH.1]
    exact Finset.mem_filter.mpr ⟨hN w hw₁ hw₂ hU hwZ,⟨hL,hU⟩⟩
  have hAbs (u : ℝ) (hu : |u|≤H) : |u+τ|≤|τ|+T+1 := by
    have H' := abs_add_le u τ
    linarith
  have hCmp (u δ : ℝ) (hu : |u|≤H) (hδ : 0<δ) :
      C*Real.log ((m:ℝ)*(|u+τ|+4))+
        D*Real.log (16*((m:ℝ)+1)*(|u+τ|+4)/c)/δ ≤
      C*Real.log ((m:ℝ)*(|τ|+T+5))+
        D*Real.log (16*((m:ℝ)+1)*(|τ|+T+5)/c)/δ := by
    have hA : |u+τ|+4≤|τ|+T+5 := by linarith [hAbs u hu]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hA hm₀.le)) hC.le
    · gcongr
  refine ⟨S,hS,H,l,hH,hl,?_,?_,?_⟩
  · intro w hwR hwI hwZ
    have hR := hNZ w hwZ
    have hLower : (2/3:ℝ)≤w.re := by linarith [hl.1,hwR.1]
    have hUpper : |w.im|≤T+2 := (abs_le.mpr hwI).trans (by linarith)
    have hwS := hN w hLower hR hUpper hwZ
    have hStrictL : l<w.re := by
      rcases lt_or_eq_of_le hwR.1 with h | h
      · exact h
      · have H' := el w hwS
        change dl≤|l-w.re| at H'
        rw [h,sub_self,abs_zero] at H'
        linarith
    have hStrictI : |w.im|<H := by
      rcases lt_or_eq_of_le (abs_le.mpr hwI) with h | h
      · exact h
      · have hwN : w∈Snear := Finset.mem_filter.mpr
          ⟨hwS,⟨by linarith [hH.1],hUpper⟩⟩
        have H' := eH w hwN
        change dh≤abs (H-abs w.im) at H'
        rw [h,sub_self,abs_zero] at H'
        linarith
    exact ⟨⟨hStrictL,hR.trans ha⟩,abs_lt.mp hStrictI⟩
  · intro v hv σ hσ
    have h := hDeriv m χ hχ σ (v+τ) dh (hl.1.le.trans hσ.1)
      (hσ.2.trans ha') hdh
    dsimp only at h
    have hEq : (σ:ℂ)+((v+τ:ℝ):ℂ)*I=(σ:ℂ)+(v:ℂ)*I+(τ:ℂ)*I := by push_cast; ring
    rw [hEq] at h
    refine (h ?_).trans (hCmp v dh hv.le hdh)
    intro ρ h₁ h₂ hI hz
    let w := ρ-(τ:ℂ)*I
    have he : w+(τ:ℂ)*I=ρ := sub_add_cancel _ _
    have hwR : w.re=ρ.re := by simp [w,Complex.sub_re,Complex.mul_re]
    have hwI : w.im-v=ρ.im-(v+τ) := by simp [w,Complex.sub_im,Complex.mul_im]; ring
    have HW := hNear v hv w (by rwa [hwR]) (by rwa [hwR]) (by rwa [hwI]) (by rwa [he])
    have hSep := eH w HW
    change dh≤abs (H-abs w.im) at hSep
    refine hSep.trans ((?_ : abs (H-abs w.im)≤abs (v-w.im)).trans ?_)
    · rw [← hv]
      exact harper_abs_lipschitz v w.im
    · have H' := Complex.abs_im_le_norm ((σ:ℂ)+(v:ℂ)*I+(τ:ℂ)*I-ρ)
      have hh : (((σ:ℂ)+(v:ℂ)*I+(τ:ℂ)*I-ρ).im)=v-w.im := by
        simp [w,Complex.sub_im,Complex.add_im,Complex.mul_im]; ring
      rwa [hh] at H'
  · intro t ht
    have h := hDeriv m χ hχ l (t+τ) dl hl.1.le (hlA.le.trans ha') hdl
    dsimp only at h
    have hEq : (l:ℂ)+((t+τ:ℝ):ℂ)*I=(l:ℂ)+(t:ℂ)*I+(τ:ℂ)*I := by push_cast; ring
    rw [hEq] at h
    refine (h ?_).trans (hCmp t dl (abs_le.mpr ht) hdl)
    intro ρ h₁ h₂ hI hz
    let w := ρ-(τ:ℂ)*I
    have he : w+(τ:ℂ)*I=ρ := sub_add_cancel _ _
    have hwR : w.re=ρ.re := by simp [w,Complex.sub_re,Complex.mul_re]
    have hwI : w.im-t=ρ.im-(t+τ) := by simp [w,Complex.sub_im,Complex.mul_im]; ring
    have hT' := abs_add_le (w.im-t) t
    rw [sub_add_cancel] at hT'
    have hu : |w.im|≤T+2 := by
      have ht' := abs_le.mpr ht
      rw [hwI] at hT'
      linarith only [hT',hI,ht',hH₁]
    have hwS := hN w (by rwa [hwR]) (by rwa [hwR]) hu (by rwa [he])
    have hSep := el w hwS
    change dl≤abs (l-w.re) at hSep
    refine hSep.trans ?_
    have H' := Complex.abs_re_le_norm ((l:ℂ)+(t:ℂ)*I+(τ:ℂ)*I-ρ)
    simpa [hwR,Complex.add_re,Complex.sub_re,Complex.mul_re] using H'

end
end Patience.Sharp
