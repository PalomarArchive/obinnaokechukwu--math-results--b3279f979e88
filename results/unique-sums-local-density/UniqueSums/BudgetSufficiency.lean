module

public import UniqueSums.OutputCounts
public import UniqueSums.RealShells

@[expose] public section

/-! # The equivalence between feasible local demands and the diagonal budget
The constructive direction first fits requests for each stream of a *single* balanced
partition, with arbitrarily small prescribed positive reservation load. At the end only
the common demand constant is decreased; the sets and the real-scale regularity remain. -/
namespace UniqueSums
open scoped BigOperators Classical

/-- The pointwise load of the actual enlarged intervals, over arbitrary finite subfamilies. -/
def Sparse {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (m : ℕ→ℕ→ℕ) (η : ℝ) : Prop :=
  ∀ h (T : Finset (Request m)), (∀ a∈T, switchBit o i (reqTop a)≤h ∧ h<rh a) →
    ∑ a∈T,((2:ℝ)^(reqLabelLen (freeCount o i) a))⁻¹≤η

theorem make_sparse_schedule {r : ℕ} {α : Fin r→ℝ} (u : DemandArray r α) (i : Fin r)
    (o : ℕ→Fin r) (R : ℝ) (hb : ∀ n, |(freeCount o i n:ℝ)-α i*n|≤R)
    (hi : 0<α i) {η : ℝ} (hη : 0<η) (hu : η<1/2) {D : ℝ}
    (hD : ∀ h N : ℕ, ∑ n ∈ Finset.Ioc h N,u.demand i n (n-h)≤D) :
    ∃ c>(0:ℝ), Nonempty (BitSchedule o i (target u c i)) ∧ Sparse o i (target u c i) η := by
  obtain ⟨G,hG⟩ := switch_distance o i hi hb
  have hD0 : 0≤D := by simpa using hD 0 0
  let X := (2:ℝ)^R*D
  let Y := (G+1:ℕ)*(2:ℝ)^(1+R)*D
  have hx : 0≤X := by dsimp [X]; positivity
  have hy : 0≤Y := by dsimp [Y]; positivity
  let c := η/(1+X+Y)
  have hc : 0<c := by dsimp [c]; positivity
  have he : c*(1+X+Y)=η := div_mul_cancel₀ _ (by positivity)
  have low : c*(2:ℝ)^R*D<1 := by
    have h := mul_le_mul_of_nonneg_left (show X≤1+X+Y by linarith) hc.le
    rw [he] at h; dsimp [X] at h; nlinarith
  have cost : (G+1:ℕ)*((2:ℝ)^(1+R)*c*D)≤η := by
    have h := mul_le_mul_of_nonneg_left (show Y≤1+X+Y by linarith) hc.le
    rw [he] at h; dsimp [Y] at h; linear_combination h
  obtain ⟨label,hlabel⟩ := assign_reservations o i u G hb hc.le hD low hu cost hG
  have room : ∀ a : Request (target u c i),rk a+1≤freeCount o i (rh a) := by
    intro a; apply target_room u i hD hc.le low a.property.1 a.property.2.1 (hb _)
    have h:=a.property.2.2
    change _<target u c i (rh a) (rk a)-2*target u c i (rh a) (rk a+1) at h
    change 0<target u c i (rh a) (rk a); omega

  let E : BitSchedule o i (target u c i) := ⟨room,label,hlabel⟩
  refine ⟨c,hc,⟨E⟩,?_⟩
  intro h T hT
  apply le_trans _ cost
  apply extended_load reqTop rh (fun a => switchBit o i (reqTop a))
    (fun a => ((2:ℝ)^(reqLabelLen (freeCount o i) a))⁻¹) (fun a => by positivity)
    (top_reservation_load u i _ hb hc.le hD low) G _ h T hT
  intro a; obtain ⟨_,_,h,_,hh⟩:=E.top_geometry a; exact ⟨hh,hG _ (by omega)⟩

theorem make_schedule {r : ℕ} {α : Fin r→ℝ} (u : DemandArray r α) (i : Fin r)
    (o : ℕ→Fin r) (R : ℝ) (hb : ∀ n, |(freeCount o i n:ℝ)-α i*n|≤R)
    (hi : 0<α i) {η : ℝ} (hη : 0<η) (hu : η<1/2) {D : ℝ}
    (hD : ∀ h N : ℕ, ∑ n ∈ Finset.Ioc h N,u.demand i n (n-h)≤D) :
    ∃ c>(0:ℝ), Nonempty (BitSchedule o i (target u c i)) := by
  obtain ⟨c,hc,E,_⟩:=make_sparse_schedule u i o R hb hi hη hu hD
  exact ⟨c,hc,E⟩

theorem schedule_facts {r : ℕ} {α : Fin r→ℝ} (u : DemandArray r α) (i : Fin r)
    (o : ℕ→Fin r) (R : ℝ) (hb : ∀ n, |(freeCount o i n:ℝ)-α i*n|≤R)
    (hi : 0<α i) (hia : α i≤1) {c : ℝ} (hc : 0<c) (E : BitSchedule o i (target (augmented u) c i)) :
    let A:=E.outputs; (∀ a∈A,0<a) ∧
      (∀ a∈A,∀ b∈A,a≠b → o (padicValInt 2 ((a:ℤ)-b))=i) ∧
      (∃ b>(0:ℝ), ∃ B>(0:ℝ),∃ X : ℝ,∀ x≥X,
       b*x^(α i)≤halfOpenCount A x (2*x) ∧ halfOpenCount A x (2*x)≤B*x^(α i)) ∧
      (∀ n k j : ℕ, 1≤k → k≤n → j<2^k → target u c i n k≤(dyadicCell A n k j).card) := by
  classical
  let A := E.outputs
  have last (n : ℕ) : target (augmented u) c i n (n+1)=0 := by
    apply target_beyond
    have H := Nat.floor_le (mul_nonneg hi.le (Nat.cast_nonneg n))
    have H' := mul_le_mul_of_nonneg_right hia (Nat.cast_nonneg n)
    have H'' : (⌊α i*n⌋₊:ℝ)≤n := by linarith
    exact Nat.lt_succ_of_le (by exact_mod_cast H'')
  have cell (n k j : ℕ) (hk : 1≤k) (hkn : k≤n) (hj : j<2^k) :
      target (augmented u) c i n k≤(dyadicCell A n k j).card :=
    E.realized_cell n k j hk hkn hj (fun l hl => target_two_le (augmented u) hc.le i n l hl) (last n)
  refine ⟨fun _ h=>h.1,fun _ ha _ hb' hne => E.output_supported ha hb' hne,?_,?_⟩
  · obtain ⟨n₀,H⟩ := exists_nat_gt (2/(α i))
    obtain ⟨n₁,H₁⟩ := pow_unbounded_of_one_lt (8/c) (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hi)
    apply shallow_regularity A hi hc (max (max 2 n₀) n₁)
    · intro n
      have HH := E.bounded_output_count n
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (show (freeCount o i n:ℝ)≤α i*n+R by have := (abs_le.mp (hb n)).2; linarith)
      rw [Real.rpow_natCast] at hpow
      exact (by exact_mod_cast HH : (((Finset.range (2^n)).filter (·∈A)).card:ℝ)≤(2:ℝ)^(freeCount o i n)).trans hpow
    · intro n hn j _ hj
      have h2n : 2≤n := by omega
      have hn₀ : n₀≤n := by omega
      have hn₁ : n₁≤n := by omega
      have had : 2≤⌊α i*n⌋₊ := by
        apply Nat.le_floor
        have h := (div_lt_iff₀ hi).mp H
        have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn₀ : (n₀:ℝ)≤n) hi.le
        push_cast; linarith
      have hnn : 8≤c*(2:ℝ)^(α i*n) := by
        have H' := pow_le_pow_right₀ (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hi).le hn₁
        have H'' := (div_lt_iff₀ hc).mp (H₁.trans_le H')
        rw [Real.rpow_mul (by norm_num),Real.rpow_natCast,mul_comm]; exact H''.le
      have hd : 1≤(augmented u).demand i n 2 := by
        change 1≤u.demand i n 2+if 2≤2 ∧ 2≤⌊α i*n⌋₊ then 1 else 0
        rw [ite_eq_left ⟨le_rfl,had⟩]; linarith [u.nonneg i n 2]
      have hc' := cell n 2 j (by decide) (by omega) (by simpa using hj)
      have hf := Nat.lt_floor_add_one (c*(2:ℝ)^(α i*n-(2:ℕ))*(augmented u).demand i n 2)
      have Hbase : (2:ℝ)^(α i*n-(2:ℕ))=(2:ℝ)^(α i*n)/4 := by norm_num [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      change _< (target (augmented u) c i n 2:ℝ)+1 at hf
      rw [Hbase] at hf
      have hprice := mul_le_mul_of_nonneg_left hd (show 0≤c*((2:ℝ)^(α i*n)/4) by positivity)
      have hcnt : (target (augmented u) c i n 2:ℝ)≤(dyadicCell A n 2 j).card := by exact_mod_cast hc'
      nlinarith
  · intro n k j hk hkn hj
    apply le_trans _ (cell n k j hk hkn hj)
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change u.demand i n k≤u.demand i n k+if _ then 1 else 0; split <;> linarith


theorem coordinate_realization {r : ℕ} {α : Fin r→ℝ} (u : DemandArray r α) (i : Fin r)
    (o : ℕ→Fin r) (R : ℝ) (hb : ∀ n, |(freeCount o i n:ℝ)-α i*n|≤R)
    (hi : 0<α i) (hia : α i≤1) (hu : BoundedBudget u) :
    ∃ c>(0:ℝ), ∃ A : Set ℕ, (∀ a∈A,0<a) ∧
      (∀ a∈A,∀ b∈A,a≠b → o (padicValInt 2 ((a:ℤ)-b))=i) ∧
      (∃ b>(0:ℝ), ∃ B>(0:ℝ),∃ X : ℝ,∀ x≥X,
       b*x^(α i)≤halfOpenCount A x (2*x) ∧ halfOpenCount A x (2*x)≤B*x^(α i)) ∧
      (∀ n k j : ℕ, 1≤k → k≤n → j<2^k → target u c i n k≤(dyadicCell A n k j).card) := by
  classical
  obtain ⟨D,hD⟩ := augmented_budget hu i
  obtain ⟨c,hc,⟨E⟩⟩ := make_schedule (augmented u) i o R hb hi (η:=1/3) (by norm_num) (by norm_num) hD
  exact ⟨c,hc,E.outputs,schedule_facts u i o R hb hi hia hc E⟩

/-- Simultaneous witness, with the stronger odd-coefficient conclusion built into the
chosen family. It uses one common lower constant at every coordinate and shell. -/
theorem budget_sufficient {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i,α i=1) (u : DemandArray r α) (hu : BoundedBudget u) :
    ∃ A, Realizes u A ∧ ∀ q : Fin r→ℤ, (∀ i,Odd (q i)) →
      Function.Injective (fun x : (i : Fin r)→A i => ∑ i,q i*((x i).val:ℤ)) := by
  classical
  obtain ⟨o,hbal⟩ := balanced_position_partition (show 0<r by omega) hα hs
  have hia (i) : α i≤1 := by
    rw [←hs]; simpa using Finset.single_le_sum (f:=α) (fun j _ => (hα j).le) (Finset.mem_univ i)
  choose c hc A hpos hsup hreg hcount using fun i => coordinate_realization u i o r
    (hbal i) (hα i) (hia i) hu
  obtain ⟨l,_,hle⟩ := Finset.exists_min_image Finset.univ c
    (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  refine ⟨A,⟨hpos,hreg,natural_sums_injective o hsup,c l,hc l,?_⟩,natural_forms_injective o hsup⟩
  intro i n k j _ hk had _ hj
  have hkn : k≤n := by
    apply le_trans had
    have h := (Nat.floor_le (mul_nonneg (hα i).le (Nat.cast_nonneg n))).trans
      (mul_le_mul_of_nonneg_right (hia i) (Nat.cast_nonneg n))
    rw [one_mul] at h; exact_mod_cast h
  apply le_trans _ (hcount i n k j hk hkn hj)
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right _ (u.nonneg ..)
  exact mul_le_mul_of_nonneg_right (hle i (Finset.mem_univ i)) (by positivity)

/-- Theorem 2 (exact dyadic criterion), both directions for all admissible arrays, with
real-scale regularity, strict positivity, and one simultaneous realizing family. -/
theorem exact_dyadic_criterion {r : ℕ} (hr : 2≤r) {α : Fin r→ℝ}
    (hα : ∀ i,0<α i) (hs : ∑ i,α i=1) (u : DemandArray r α) :
    (∃ A,Realizes u A) ↔ BoundedBudget u := by
  constructor
  · rintro ⟨A,hA⟩; exact budget_necessary hr hα hs hA
  · intro hb; obtain ⟨A,hA,_⟩:=budget_sufficient hr hα hs u hb; exact ⟨A,hA⟩

end UniqueSums
