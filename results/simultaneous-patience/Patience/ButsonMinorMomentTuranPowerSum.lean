module
public import Patience.ButsonMinorMomentTuranRadius
public import Patience.ButsonMinorMomentTuranSeparator
public import Patience.ButsonMinorMomentTuranCoeff
public import Mathlib.Data.Fintype.EquivFin

/-! The Sós–Turán §8 test polynomial applied to the actual finite
list of normalized complex numbers. Multiplicities are retained in
the power sums; interpolation only requires distinct exterior values. -/

@[expose] public section
namespace Patience.Sharp
open Complex Set Finset Polynomial
noncomputable section

theorem source_sos_turan_power_sum_radius {n m : ℕ} (hn : 0<n)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖≤1) (hmax : ∃ i, ‖z i‖=1)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ k : ℕ, m+1≤k ∧ k≤m+n ∧
      δ^m*((1-δ)/32)^n ≤ ‖∑ i, z i^k‖ := by
  classical
  obtain ⟨r,hr,hsep⟩ := source_sos_turan_radius_partial hn z hz hδ hδ'
  have hr0 := hδ.trans_le hr.1
  let D : ℝ := ((1-δ)/8)^n
  have hD : 0 < D := by dsimp [D]; positivity
  have hs (w : ℂ) (hw : ‖w‖=r) (S : Finset (Fin n)) :
      D ≤ ∏ i∈S, ‖w-z i‖ := by
    have hh : (2:ℝ)^(n-S.card) ≤ 2^n :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h0 : 0 ≤ ((1-δ)/4)^n := by positivity
    refine le_trans ?_ (hsep w hw S)
    calc
      D = ((1-δ)/4)^n / (2:ℝ)^n := by dsimp [D]; rw [← div_pow]; congr 1; ring
      _ ≤ (2*((1-δ)/4)^n)/(2:ℝ)^n := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
  have hnorm (i : Fin n) : ‖z i‖ ≠ r := by
    intro he
    have hh := hs (z i) he {i}
    rw [Finset.prod_singleton,sub_self,norm_zero] at hh
    exact (not_le.mpr hD) hh
  let A := univ.filter (fun i : Fin n => ‖z i‖<r)
  let O := univ.filter (fun i : Fin n => r<‖z i‖)
  have hA (i : Fin n) : i∈A ↔ ‖z i‖<r := by simp [A]
  have hO (i : Fin n) : i∈O ↔ r<‖z i‖ := by simp [O]
  have hdis : Disjoint A O := Finset.disjoint_left.mpr (fun i hi hj =>
    lt_asymm ((hA i).mp hi) ((hO i).mp hj))
  let V := O.image z
  let l := V.card
  let en := V.equivFin.symm
  let v (j : ℕ) : ℂ := if hj : j<l then (en ⟨j,hj⟩).val else 0
  have hv (j : ℕ) (hj : j<l) : v j ∈ V := by
    simp only [v,dite_eq_left hj]
    exact (en ⟨j,hj⟩).property
  have hpre (j : ℕ) (hj : j<l) : ∃ i∈O, z i=v j := mem_image.mp (hv j hj)
  let q (j : ℕ) : Fin n := if hj : j<l then (hpre j hj).choose else ⟨0,hn⟩
  have hq (j : ℕ) (hj : j<l) : q j∈O ∧ z (q j)=v j := by
    simp only [q,dite_eq_left hj]
    exact (hpre j hj).choose_spec
  have hvInj : Set.InjOn v (range l : Finset ℕ) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    simp only [v,dite_eq_left hi',dite_eq_left hj'] at hij
    exact congrArg Fin.val (en.injective (Subtype.ext hij))
  have hvnorm : ∀ j<l, r<‖v j‖ ∧ ‖v j‖≤1 := fun j hj => by
    rw [← (hq j hj).2]
    exact ⟨(hO _).mp (hq j hj).1,hz _⟩
  have hvcover (i : Fin n) (hi : i∈O) : ∃ j<l, v j=z i := by
    let u : V := ⟨z i,mem_image_of_mem _ hi⟩
    let j := en.symm u
    refine ⟨j.val,j.isLt,?_⟩
    have hj : j.val < l := j.isLt
    simp only [v,dite_eq_left hj]
    exact congrArg Subtype.val (en.apply_symm_apply u)
  have hAcard : A.card+l ≤ n := by
    have hV : l ≤ O.card := card_image_le
    have hAO : (A∪O).card ≤ n := by
      simpa only [card_univ,Fintype.card_fin] using Finset.card_le_card (subset_univ (A∪O))
    rw [card_union_of_disjoint hdis] at hAO
    omega
  have hksep (k : ℕ) (hk : k<l) (w : ℂ) (hw : ‖w‖=r) :
      D ≤ (∏ j∈A, ‖w-z j‖)*(∏ i∈range (k+1), ‖w-v i‖) := by
    have hqmem (i : ℕ) (hi : i∈range (k+1)) : i<l := by
      have := mem_range.mp hi
      omega
    have hqInj : Set.InjOn q (range (k+1) : Finset ℕ) := by
      intro i hi j hj he
      have hi' := hqmem i hi
      have hj' := hqmem j hj
      exact hvInj (mem_range.mpr hi') (mem_range.mpr hj')
        (((hq i hi').2).symm.trans ((congrArg z he).trans (hq j hj').2))
    let S := (range (k+1)).image q
    have hsubset : S⊆O := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (hq j (hqmem j hj)).1
    have hh := hs w hw (A∪S)
    rw [prod_union (hdis.mono_right hsubset), prod_image hqInj] at hh
    refine hh.trans_eq (congrArg ((∏ j∈A, ‖w-z j‖)* ·) ?_)
    exact prod_congr rfl fun i hi => by rw [(hq i (hqmem i hi)).2]
  let E := sourceTuranExterior A z m
  let F := Lagrange.interpolate (range l) v (E ∘ v)
  let P := Lagrange.nodal A z * F
  have hdegree : P.degree < n := by
    have hFd := Lagrange.degree_interpolate_lt (E ∘ v) hvInj
    change F.degree < (range l).card at hFd
    rw [card_range,Nat.cast_withBot] at hFd
    change (Lagrange.nodal A z * F).degree < n
    rw [degree_mul,Lagrange.degree_nodal,Nat.cast_withBot,Nat.cast_withBot]
    have hp : (A.card : WithBot ℕ) + F.degree < (A.card+l : ℕ) := by
      rw [Nat.cast_withBot]
      exact WithBot.add_lt_add_left (by simp) hFd
    rw [Nat.cast_withBot] at hp
    exact hp.trans_le (WithBot.coe_le_coe.mpr hAcard)
  have hPnat : P.natDegree < n := by
    by_cases he : P=0
    · simpa [he] using hn
    · exact (natDegree_lt_iff_degree_lt he).mpr hdegree
  have hvalO (i : Fin n) (hi : i∈O) : z i^(m+1)*P.eval (z i)=1 := by
    obtain ⟨j,hj,hjj⟩ := hvcover i hi
    have hF : F.eval (z i)=E (z i) := by
      rw [← hjj]
      exact Lagrange.eval_interpolate_at_node _ hvInj (mem_range.mpr hj)
    change z i^(m+1)*(Lagrange.nodal A z*F).eval (z i)=1
    rw [eval_mul,hF,Lagrange.eval_nodal]
    change z i^(m+1)*((∏ j∈A, (z i-z j))*sourceTuranExterior A z m (z i))=1
    rw [sourceTuranExterior,← mul_assoc]
    apply mul_inv_cancel₀
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp (hr0.trans ((hO i).mp hi)))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun he => by
      have hji := congrArg norm he
      exact lt_asymm ((hO i).mp hi) (hji ▸ (hA j).mp hj))
  have hval (i : Fin n) : z i^(m+1)*P.eval (z i)=0 ∨ z i^(m+1)*P.eval (z i)=1 := by
    by_cases h : i∈A
    · left
      simp only [P,eval_mul,Lagrange.eval_nodal_at_node h,zero_mul,mul_zero]
    · right
      exact hvalO i ((hO i).mpr (lt_of_le_of_ne
        (le_of_not_gt (fun hh => h ((hA i).mpr hh))) (Ne.symm (hnorm i))))
  have hval1 : ∃ i, z i^(m+1)*P.eval (z i)=1 := by
    obtain ⟨i,hi⟩ := hmax
    have hiO : i∈O := (hO i).mpr (lt_of_le_of_ne (hi ▸ hr.2) (Ne.symm (hnorm i)))
    exact ⟨i,hvalO i hiO⟩
  have hsum (i : Fin n) :
      (∑ j∈range n, P.coeff j*z i^(m+1+j)) = z i^(m+1)*P.eval (z i) := by
    rw [P.eval_eq_sum_range' hPnat,mul_sum]
    exact sum_congr rfl (fun j _ => by rw [pow_add]; ring)
  obtain ⟨k,hk,hk',hkB⟩ := source_sos_turan_separator_power_sum hn z P.coeff
    (fun i => by rw [hsum]; exact hval i)
    (by simpa only [hsum] using hval1)
  change 1 ≤ ‖∑ i, z i^k‖ * sourceTuranCoeffMass n P at hkB
  have hmass := source_turan_test_polynomial_mass n v hvInj hr0 hr.2 hvnorm A z
    (fun j hj => (hA j).mp hj) m hD hksep
  change sourceTuranCoeffMass n P ≤ _ at hmass
  have hn2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (show n ≤ 2^n from n.lt_two_pow_self.le)
  have hl2 : (l:ℝ) ≤ 2^n := (by exact_mod_cast (show l ≤ n by omega) : (l:ℝ) ≤ n).trans hn2
  have hp2 : (2:ℝ)^(A.card+l) ≤ 2^n := pow_le_pow_right₀ (by norm_num) hAcard
  have hδr : δ^m ≤ r^m := pow_le_pow_left₀ hδ.le hr.1 _
  have hden := mul_le_mul_of_nonneg_right hδr hD.le
  have hmass' : sourceTuranCoeffMass n P ≤ ((2:ℝ)^n*2^n)*(δ^m*D)⁻¹ := by
    refine hmass.trans (mul_le_mul (mul_le_mul hl2 hp2 (by positivity) (by positivity))
      (inv_anti₀ (mul_pos (pow_pos hδ _) hD) hden) (by positivity) (by positivity))
  have hB := hkB.trans (mul_le_mul_of_nonneg_left hmass' (norm_nonneg _))
  have hsmall : δ^m*((1-δ)/32)^n =
      (δ^m*D)/((2:ℝ)^n*2^n) := by
    dsimp [D]
    rw [← mul_pow, mul_div_assoc, ← div_pow]
    congr 2
    ring
  refine ⟨k,hk,hk',?_⟩
  rw [hsmall,div_le_iff₀ (by positivity)]
  have hB' : 1 ≤ (‖∑ i, z i^k‖*((2:ℝ)^n*2^n))/(δ^m*D) := by
    simpa only [div_eq_mul_inv,mul_assoc] using hB
  simpa only [one_mul] using (le_div_iff₀ (mul_pos (pow_pos hδ _) hD)).mp hB'

/-- A self-contained weaker power-sum constant from the source
Sós–Turán construction (not the sharper Kolesnik–Straus constant). -/
theorem source_sos_turan_power_sum_normalized {n m : ℕ} (hn : 0<n)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖≤1) (hmax : ∃ i, ‖z i‖=1) :
    ∃ k : ℕ, m+1≤k ∧ k≤m+n ∧
      ((n:ℝ)/(32*Real.exp 1*(m+n+1)))^n ≤ ‖∑ i, z i^k‖ := by
  let a : ℝ := (m:ℝ)+1
  let b : ℝ := (n:ℝ)
  let δ := a/(a+b)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by change 0 < (n:ℝ); exact_mod_cast hn
  have hab := add_pos ha hb
  have hd : 0<δ := div_pos ha hab
  have hd' : δ<1 := (div_lt_one hab).mpr (by linarith)
  obtain ⟨k,hk,hk',hsmall⟩ := source_sos_turan_power_sum_radius (m := m) hn z hz hmax hd hd'
  have hinv : δ⁻¹ = b/a+1 := by dsimp [δ]; field_simp; ring
  have hinvB : (δ^m)⁻¹ ≤ Real.exp b := by
    calc
      _ = (δ⁻¹)^m := by rw [inv_pow]
      _ ≤ Real.exp (b/a)^m := by
        rw [hinv]
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp ((m:ℝ)*(b/a)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ ha).mpr (by dsimp [a,b]; nlinarith [show 0 ≤ (n:ℝ) by positivity]))
  have hδpow : (Real.exp b)⁻¹ ≤ δ^m := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos hd _)) hinvB
  have hmul := mul_le_mul_of_nonneg_right hδpow (by positivity : 0≤((1-δ)/32)^n)
  refine ⟨k,hk,hk',?_⟩
  refine (le_of_eq ?_).trans (hmul.trans hsmall)
  rw [← show Real.exp 1^n = Real.exp b from by rw [← Real.exp_natCast_mul,mul_one],
    ← inv_pow,← mul_pow]
  congr 1
  dsimp [δ,a,b]
  field_simp
  ring

/-- The same exact window and constant for any sufficiently large
finite index list and any specified positive maximal modulus. -/
theorem source_sos_turan_power_sum {n m : ℕ} (hn : 0<n)
    (z : Fin n → ℂ) (i₀ : Fin n) (h0 : 0<‖z i₀‖)
    (hz : ∀ i, ‖z i‖≤‖z i₀‖) :
    ∃ k : ℕ, m+1≤k ∧ k≤m+n ∧
      ((n:ℝ)/(32*Real.exp 1*(m+n+1)))^n * ‖z i₀‖^k ≤ ‖∑ i, z i^k‖ := by
  have h0' := norm_pos_iff.mp h0
  let w (i : Fin n) := z i/z i₀
  have hw (i : Fin n) : ‖w i‖ ≤ 1 := by
    rw [show w i = z i/z i₀ from rfl,norm_div,div_le_one h0]
    exact hz i
  have hw0 : ‖w i₀‖=1 := by simp [w,h0']
  obtain ⟨k,hk,hk',h⟩ := source_sos_turan_power_sum_normalized hn w hw ⟨i₀,hw0⟩
  refine ⟨k,hk,hk',?_⟩
  have hrew : (∑ i, w i^k) = (∑ i, z i^k)/(z i₀)^k := by
    simp only [w,div_pow,sum_div]
  rw [hrew,norm_div,norm_pow] at h
  exact (le_div_iff₀ (pow_pos h0 _)).mp h

end
end Patience.Sharp
end
