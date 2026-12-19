module

public import UniqueSums.CellRealization

@[expose] public section

/-! # Counting bounded outputs and passing from bit ownership to integer linear forms -/
namespace UniqueSums
open scoped BigOperators Classical
namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ} (E : BitSchedule o i m)

theorem encode_lower_congr {v w n : ℕ}
    (he : v % 2^(freeCount o i n)=w % 2^(freeCount o i n)) (j : ℕ) (hj : j<n) :
    (E.encode v).testBit j=(E.encode w).testBit j := by
  have hinput (b : ℕ) (hb : b<freeCount o i n) : v.testBit b=w.testBit b := by
    simpa [Nat.testBit_mod_two_pow,hb] using congrArg (fun t : ℕ => t.testBit b) he
  by_cases ho : o j=i
  · rw [E.encode_free v ho,E.encode_free w ho]; exact hinput _ (free_strict o ho hj)
  apply Bool.eq_iff_iff.mpr; rw [E.encode_bits,E.encode_bits]
  have hh := freeCount_mono o i hj.le
  exact ⟨E.write_nonfree_transfer ho (fun b h => hinput b (lt_of_lt_of_le h hh)),
    E.write_nonfree_transfer ho (fun b h => (hinput b (lt_of_lt_of_le h hh)).symm)⟩

theorem bounded_output_count (n : ℕ) :
    ((Finset.range (2^n)).filter (· ∈ E.outputs)).card ≤ 2^(freeCount o i n) := by
  classical
  let S := (Finset.range (2^n)).filter (· ∈ E.outputs)
  have hv (x : S) : ∃ v, E.encode v=x.val := (Finset.mem_filter.mp x.property).2.2
  let v := fun x : S => (hv x).choose
  let F := fun x : S => (⟨v x % 2^(freeCount o i n),Nat.mod_lt _ (by positivity)⟩ : Fin (2^(freeCount o i n)))
  have inj : Function.Injective F := by
    intro x y he; apply Subtype.ext
    have hx : x.val<2^n := Finset.mem_range.mp (Finset.mem_filter.mp x.property).1
    have hy : y.val<2^n := Finset.mem_range.mp (Finset.mem_filter.mp y.property).1
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j<n
    · rw [←(hv x).choose_spec,←(hv y).choose_spec]
      exact E.encode_lower_congr (n:=n) (congrArg Fin.val he) j hj
    · have hpow:=Nat.pow_le_pow_right (Nat.zero_lt_two) (show n≤j by omega)
      rw [Nat.testBit_eq_false_of_lt (hx.trans_le hpow),Nat.testBit_eq_false_of_lt (hy.trans_le hpow)]
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective F inj

end BitSchedule

/-- The common digit ownership argument, directly for natural outputs and arbitrary odd
integer coefficients; this covers ordinary sums as a special case. -/
theorem natural_forms_injective {r : ℕ} {A : Fin r→Set ℕ} (o : ℕ→Fin r)
    (hs : ∀ i, ∀ x∈A i, ∀ y∈A i, x≠y → o (padicValInt 2 ((x:ℤ)-y))=i)
    (q : Fin r→ℤ) (hq : ∀ i, Odd (q i)) :
    Function.Injective (fun x : (i : Fin r)→A i => ∑ i,q i*((x i).val:ℤ)) := by
  classical
  intro x y he
  let B := fun i => (Int.ofNat '' A i)
  let S := fun i => {j | o j=i}
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij; apply Set.disjoint_left.mpr; intro k hk1 hk2; exact hij (hk1.symm.trans hk2)
  have hsup (i : Fin r) : SupportedDiffs (B i) (S i) := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ hne
    exact hs i _ ha _ hb (by intro h; subst b; contradiction)
  let lift := fun (z : (i : Fin r)→A i) (i : Fin r) => (⟨(z i).val,⟨(z i).val,(z i).property,rfl⟩⟩ : B i)
  have h := odd_form_injective B S hd hsup q hq (a₁:=lift x) (a₂:=lift y) he
  funext i; apply Subtype.ext
  have H : ((x i).val:ℤ)=((y i).val:ℤ) := congrArg Subtype.val (congrFun h i)
  exact_mod_cast H

theorem natural_sums_injective {r : ℕ} {A : Fin r→Set ℕ} (o : ℕ→Fin r)
    (hs : ∀ i, ∀ x∈A i, ∀ y∈A i, x≠y → o (padicValInt 2 ((x:ℤ)-y))=i) : UniqueSumsFamily A := by
  intro x y he; apply natural_forms_injective o hs (fun _ => 1) (fun _ => odd_one)
  simp only [one_mul]; exact_mod_cast he

end UniqueSums
