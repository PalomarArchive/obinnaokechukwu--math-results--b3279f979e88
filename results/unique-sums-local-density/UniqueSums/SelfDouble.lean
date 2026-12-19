module

public import UniqueSums.DoubleLocal
public import UniqueSums.LowerDensity

@[expose] public section

/-! # The simultaneous self-double construction
The second set is the literal image of the first under multiplication by two. Both
programs are derived from the same bit schedule and the theorem concerns their true sumset. -/
namespace UniqueSums
open scoped BigOperators Classical Pointwise

def twoFamily (A B : Set ℕ) (i : Fin 2) := if i=0 then A else B
@[simp] theorem twoFamily_zero (A B : Set ℕ) : twoFamily A B 0=A := by simp [twoFamily]
@[simp] theorem twoFamily_one (A B : Set ℕ) : twoFamily A B 1=B := by simp [twoFamily]

theorem sum_two (A B : Set ℕ) : sumFamily (twoFamily A B)=A+B := by
  ext n; constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(v 0).val,by simpa using (v 0).property,(v 1).val,by simpa using (v 1).property,by simp [Fin.sum_univ_two]⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    let v : (i : Fin 2)→twoFamily A B i := Fin.cons ⟨a,ha⟩ (Fin.cons ⟨b,hb⟩ (fun i => Fin.elim0 i))
    exact ⟨v,by simp [v,Fin.sum_univ_two]⟩

theorem double_supported {A : Set ℕ} (H : ∀ a∈A,∀ b∈A,a≠b → parityOwner (padicValInt 2 ((a:ℤ)-b))=0)
    (i : Fin 2) : ∀ a∈twoFamily A (doubleSet A) i,∀ b∈twoFamily A (doubleSet A) i,a≠b →
      parityOwner (padicValInt 2 ((a:ℤ)-b))=i := by
  fin_cases i
  · exact H
  · change ∀ a∈doubleSet A, ∀ b∈doubleSet A, a≠b → parityOwner (padicValInt 2 ((a:ℤ)-b))=1
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne
    change 2*a≠2*b at hne
    have hd : (a:ℤ)-b≠0 := sub_ne_zero.mpr (by exact_mod_cast (show a≠b by omega))
    change parityOwner (padicValInt 2 (((2*a:ℕ):ℤ)-(2*b:ℕ)))=1
    push_cast
    rw [←mul_sub,padicValInt.mul (by decide) hd, show padicValInt 2 (2:ℤ)=1 from padicValInt_self (p:=2)]
    have H' := (owner0_iff _).mp (H a ha b hb (by omega)); apply (owner1_iff _).mpr; omega

theorem self_double_full {ε : ℝ} (he : 0<ε) :
    ∃ A : Set ℕ,A.Infinite ∧ (∀ a∈A,0<a) ∧
      Function.Injective (fun z : A × doubleSet A => z.1.val+z.2.val) ∧
      (∀ c>(0:ℝ),∃ b>(0:ℝ),∃ X : ℝ,∀ x≥X,
        b*Real.sqrt x≤min (prefCount A ((1+c)*x)-prefCount A x)
          (prefCount (doubleSet A) ((1+c)*x)-prefCount (doubleSet A) x)) ∧
      SqrtOrder A ∧ SqrtOrder (doubleSet A) ∧ GapUpper A (1/2) ∧ GapUpper (doubleSet A) (1/2) ∧
      1-ε≤lowerDensity (A+doubleSet A) := by
  classical
  obtain ⟨L,hL,η,hη,hη',price⟩:=coverage_parameters 2 he
  obtain ⟨D,hD⟩:=augmented_budget doubled_budget (0:Fin 2)
  obtain ⟨c,hc,⟨E⟩,sp⟩:=make_sparse_schedule (augmented doubledDemand) 0 parityOwner 1 (parity_balanced 0)
    (by norm_num [halfExp]) hη hη' hD
  let A:=E.outputs
  let B:=doubleSet A
  let F:=twoFamily A B
  have base:=schedule_facts doubledDemand 0 parityOwner 1 (parity_balanced 0)
    (by norm_num [halfExp]) (by norm_num [halfExp]) hc E
  have hu : UniqueSumsFamily F := natural_sums_injective parityOwner (double_supported base.2.1)
  let en : (i : Fin 2) → CoverEncoder parityOwner i (F i) η := Fin.cons (E.asEncoder sp) (Fin.cons (shiftedEncoder E sp) (fun i => Fin.elim0 i))
  have cov := coverage_density F parityOwner hL hη.le price en hu
    (rank_eventually_large parityOwner halfExp 1 (by intro i; norm_num [halfExp]) parity_balanced L)
  have hpair : Function.Injective (fun z : A × B=>z.1.val+z.2.val) := by
    let v (z : A × B) : (i : Fin 2)→F i := Fin.cons z.1 (Fin.cons z.2 (fun i => Fin.elim0 i))
    intro z w hx; have H : v z=v w := hu (by
      change (∑ i,((v z i).val))=(∑ i,((v w i).val))
      rw [Fin.sum_univ_two,Fin.sum_univ_two]
      exact hx)
    exact Prod.ext (congrArg (fun t=>t 0) H) (congrArg (fun t=>t 1) H)
  have inf : A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a; obtain ⟨b,hb,Bb,hB,X,H⟩:=base.2.2.1
    let x:=max ((a:ℝ)+1) X
    have hx : 0<x := (show 0<(a:ℝ)+1 by positivity).trans_le (le_max_left ..)
    have pos := (mul_pos hb (Real.rpow_pos_of_pos hx _)).trans_le (H x (le_max_right ..)).1
    change 0<((regWindow A x).card:ℝ) at pos
    obtain ⟨t,ht⟩:=Finset.card_pos.mp (by exact_mod_cast pos : 0<(regWindow A x).card)
    obtain ⟨htA,hgt,_⟩:=(Finset.mem_filter.mp ht).2
    refine ⟨t,htA,?_⟩
    have Ht : (a:ℝ)+1≤t := (le_max_left ..).trans hgt
    exact_mod_cast (show (a:ℝ)<t by linarith)
  obtain ⟨localA,gapA⟩:=doubled_local_from_schedule hc E
  obtain ⟨ordA,ordB⟩:=sqrt_from_even E (localA 1 (by norm_num))
  refine ⟨A,inf,base.1,hpair,?_,ordA,ordB,gapA,double_gap gapA,?_⟩
  · intro t ht; obtain ⟨d,hd,X,hX⟩:=localA t ht
    obtain ⟨b,hb,Y,hY⟩:=lower_local_double (localA t ht)
    refine ⟨min d b,lt_min hd hb,max X Y,?_⟩; intro x hx; apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg x)).trans (hX x ((le_max_left ..).trans hx))
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg x)).trans (hY x ((le_max_right ..).trans hx))
  · simpa only [F,B,sum_two] using cov

end UniqueSums
