module
public import Patience.ButsonMinorMomentTZMangoldtTails
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual finite prime prefix and partial summation in the logarithmic
variable for Thorner–Zaman (4.7). -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset MeasureTheory Set
open scoped MeasureTheory
noncomputable section

/-- Exact prime prefix on the fixed log window. -/
def sourceTZPrimePrefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t a x : ℝ) : ℂ :=
  ∑ p∈(Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime,
    sourceTZMangoldtTwist χ t p

/-- The actual prime coefficient in the source prefix equals the
usual log-weighted exponential, with the negative sign in the phase. -/
theorem source_tz_twist_prime_exp {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    sourceTZMangoldtTwist χ t p =
      ((Real.log (p:ℝ)/(p:ℝ):ℝ):ℂ)*χ p*Complex.exp (-(Real.log (p:ℝ):ℂ)*(t:ℂ)*I) := by
  have hp0 : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [sourceTZMangoldtTwist,LSeries.term_of_ne_zero hp.ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime hp,Complex.cpow_add _ _ hp0,
    Complex.cpow_one,Complex.cpow_def_of_ne_zero hp0,← Complex.natCast_log,
    Complex.ofReal_div,Complex.ofReal_natCast]
  rw [show (Real.log (p:ℝ):ℂ)*((t:ℂ)*I)=
    (Real.log (p:ℝ):ℂ)*(t:ℂ)*I by ring,
    show -(Real.log (p:ℝ):ℂ)*(t:ℂ)*I = -((Real.log (p:ℝ):ℂ)*(t:ℂ)*I) by ring,Complex.exp_neg]
  field_simp

private theorem source_tz_indicator_Ici_integral {a b u : ℝ} (hau : a<u) (hub : u≤b)
    (F : ℝ → ℂ) :
    (∫ x in a..b, Set.indicator (Set.Ici u) F x) = ∫ x in u..b,F x := by
  rw [intervalIntegral.integral_of_le (hau.le.trans hub), intervalIntegral.integral_of_le hub,
    MeasureTheory.integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have hSet : Set.Ici u∩Set.Ioc a b=Set.Icc u b := by
    ext x
    simp only [mem_inter_iff,Set.mem_Ici,Set.mem_Ioc,Set.mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hau.trans_le h.1,h.2⟩⟩
  rw [hSet,integral_Icc_eq_integral_Ioc]

private theorem source_tz_prime_abel_finite {ι : Type*} (S : Finset ι)
    {a b : ℝ} (_hab : a≤b) (u : ι → ℝ) (hu : ∀ i∈S, a<u i ∧ u i≤b)
    (A : ι → ℂ) (F G : ℝ → ℝ) (hD : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) :
    (∑ i∈S, (F (u i):ℂ)*A i) =
      (F b:ℂ)*(∑ i∈S,A i) -
        ∫ x in a..b, (G x:ℂ)*(∑ i∈S, if u i≤x then A i else 0) := by
  classical
  let T (i : ι) (x : ℝ) : ℂ := Set.indicator (Set.Ici (u i)) (fun x => (G x:ℂ)*A i) x
  have hT (i : ι) : IntervalIntegrable (T i) volume a b := by
    apply IntervalIntegrable.mono_set _ (Set.Subset.refl _)
    rw [intervalIntegrable_iff]
    exact ((Complex.continuous_ofReal.comp hG).mul continuous_const).integrableOn_uIoc.indicator
      measurableSet_Ici
  have hInt (i : ι) (hi : i∈S) :
      (∫ x in a..b, T i x) = (F b:ℂ)*A i-(F (u i):ℂ)*A i := by
    rw [source_tz_indicator_Ici_integral (hu i hi).1 (hu i hi).2 _]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((hD x).ofReal_comp).mul_const (A i))
      (((Complex.continuous_ofReal.comp hG).mul continuous_const).intervalIntegrable _ _)
  have hs (x : ℝ) : (G x:ℂ)*(∑ i∈S, if u i≤x then A i else 0) = ∑ i∈S, T i x := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by by_cases h : u i≤x <;> simp [T,h])
  simp_rw [hs]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hT i),sum_congr rfl hInt, sum_sub_distrib,
    ← mul_sum]
  ring

private theorem source_tz_prime_prefix_as_steps {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a x b : ℝ) (hxb : x≤b) :
    sourceTZPrimePrefix χ t a x =
      ∑ p∈(Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime,
        if Real.log (p:ℝ)≤x then sourceTZMangoldtTwist χ t p else 0 := by
  classical
  rw [sourceTZPrimePrefix,← sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · intro h
    have hp : 0<(p:ℝ) := by exact_mod_cast h.2.pos
    have hh := (Nat.le_floor_iff (Real.exp_pos x).le).mp h.1.2
    exact ⟨⟨⟨h.1.1,h.1.2.trans (Nat.floor_le_floor (Real.exp_le_exp.mpr hxb))⟩,h.2⟩,
      (Real.log_le_iff_le_exp hp).mpr hh⟩
  · intro h
    have hp : 0<(p:ℝ) := by exact_mod_cast h.1.2.pos
    exact ⟨⟨h.1.1.1,(Nat.le_floor_iff (Real.exp_pos x).le).mpr
      ((Real.log_le_iff_le_exp hp).mp h.2)⟩,h.1.2⟩

/-- Exact partial summation for the finite published prime twist,
written in log coordinates so the measure is dx rather than du/u. -/
theorem source_tz_prime_abel {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a b : ℝ) (hab : a≤b)
    (F G : ℝ → ℝ) (hD : ∀ x, HasDerivAt F (G x) x) (hG : Continuous G) :
    (∑ p∈(Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime,
      (F (Real.log (p:ℝ)):ℂ)*sourceTZMangoldtTwist χ t p) =
      (F b:ℂ)*sourceTZPrimePrefix χ t a b-
        ∫ x in a..b, (G x:ℂ)*sourceTZPrimePrefix χ t a x := by
  let S := (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime
  have hU (p : ℕ) (hp : p∈S) : a<Real.log (p:ℝ) ∧ Real.log (p:ℝ)≤b := by
    obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Ioc] at hmem
    have hp0 : 0<(p:ℝ) := by exact_mod_cast hp'.pos
    exact ⟨(Real.lt_log_iff_exp_lt hp0).mpr ((Nat.floor_lt (Real.exp_pos a).le).mp hmem.1),
      (Real.log_le_iff_le_exp hp0).mpr ((Nat.le_floor_iff (Real.exp_pos b).le).mp hmem.2)⟩
  rw [source_tz_prime_abel_finite S hab (fun p => Real.log (p:ℝ)) hU
    (sourceTZMangoldtTwist χ t) F G hD hG]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hxb : x≤b := (Set.uIcc_of_le hab ▸ hx).2
  change (G x:ℂ)*(∑ p∈S, if Real.log (p:ℝ)≤x then sourceTZMangoldtTwist χ t p else 0)=
    (G x:ℂ)*sourceTZPrimePrefix χ t a x
  rw [source_tz_prime_prefix_as_steps χ t a x b hxb]


theorem source_tz_prime_prefix_intervalIntegrable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a b : ℝ) (hab : a≤b) :
    IntervalIntegrable (sourceTZPrimePrefix χ t a) volume a b := by
  classical
  let S := (Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime
  let T (p : ℕ) (x : ℝ) :=
    Set.indicator (Set.Ici (Real.log (p:ℝ))) (fun _ => sourceTZMangoldtTwist χ t p) x
  have hI (p : ℕ) : IntervalIntegrable (T p) volume a b := by
    rw [intervalIntegrable_iff]
    exact continuous_const.integrableOn_uIoc.indicator measurableSet_Ici
  have hh : IntervalIntegrable (fun x => ∑ p∈S, T p x) volume a b := by
    rw [show (fun x => ∑ p∈S, T p x) = ∑ p∈S,T p from
      funext (fun z => (Finset.sum_apply z S T).symm)]
    exact IntervalIntegrable.sum S (fun p _ => hI p)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hh ⊢
  apply hh.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  rw [source_tz_prime_prefix_as_steps χ t a x b (Set.mem_Ioc.mp hx).2]
  exact sum_congr rfl (fun p _ => by by_cases hp : Real.log (p:ℝ)≤x <;> simp [T,hp])

end
end Patience.Sharp
end
