module

public import UniqueSums.Requests

@[expose] public section

/-! # Budget of requests crossing a common bit position
The integer level excess, not the entire level count, is charged. We group requests by
their true height, true depth and copy number and dominate the sum by the exact telescoping
count. Uniform bounds quantify over arbitrary finite subsets, including unbounded heights. -/

namespace UniqueSums
open scoped BigOperators Classical

abbrev RawRequest := (_ : ℕ) × (_ : ℕ) × ℕ

def excess (m : ℕ → ℕ → ℕ) (n k : ℕ) := m n k-2*m n (k+1)
abbrev Request (m : ℕ → ℕ → ℕ) := {z : RawRequest // 1≤z.2.1 ∧ z.2.1≤z.1 ∧ z.2.2<excess m z.1 z.2.1}
abbrev rh {m : ℕ→ℕ→ℕ} (a : Request m) : ℕ := a.val.1
abbrev rk {m : ℕ→ℕ→ℕ} (a : Request m) : ℕ := a.val.2.1

private theorem level_cost (m : ℕ → ℕ) (hm : ∀ k,1≤k → 2*m (k+1)≤m k)
    (n k s : ℕ) (hk : 1≤k) (_hkn : k≤n) :
    ∑ l ∈ Finset.Ico k (n+1), (m l-2*m (l+1):ℕ)*(2:ℝ)^(1+(l:ℝ)-s) ≤
      (2:ℝ)^(1+(k:ℝ)-s)*(m k) := by
  rw [Finset.sum_Ico_eq_sum_range]
  let L := n+1-k
  have ht := split_requests m hm hk L
  have H : ∑ t ∈ Finset.range L, 2^t*(m (k+t)-2*m (k+t+1)) ≤ m k := by omega
  have H' : ∑ t ∈ Finset.range L, (2:ℝ)^t * ((m (k+t)-2*m (k+t+1):ℕ):ℝ) ≤ (m k:ℝ) := by
    exact_mod_cast H
  change (∑ t ∈ Finset.range L,_) ≤ _
  calc _ = ∑ t ∈ Finset.range L, (2:ℝ)^(1+(k:ℝ)-s) * ((2:ℝ)^t * ((m (k+t)-2*m (k+t+1):ℕ):ℝ)) := by
         apply Finset.sum_congr rfl
         intro t _
         push_cast
         rw [show 1+((k:ℝ)+t)-s=(1+k-s)+t by ring,Real.rpow_add (by norm_num),Real.rpow_natCast]; ring
       _ = _ := by rw [←Finset.mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg (by norm_num) _)

/-- Exact version of the top-block estimate in equation (load), for any finite collection. -/
theorem top_reservation_load {r : ℕ} {α : Fin r → ℝ} (u : DemandArray r α) (i : Fin r)
    (s : ℕ→ℕ) {R D c : ℝ} (hbal : ∀ n, |(s n:ℝ)-α i*n|≤R) (hc : 0≤c)
    (hD : ∀ h N : ℕ, ∑ n ∈ Finset.Ioc h N,u.demand i n (n-h)≤D)
    (hsmall : c*(2:ℝ)^R*D<1) (h : ℕ) (T : Finset (Request (target u c i)))
    (hT : ∀ a ∈ T,rh a-rk a ≤ h ∧ h<rh a) :
    ∑ a ∈ T,((2:ℝ)^(s (rh a)-rk a-1))⁻¹ ≤ (2:ℝ)^(1+R)*c*D := by
  classical
  let m := target u c i
  let N := T.image rh
  let G : Finset RawRequest := N.sigma fun n =>
    (Finset.Ico (n-h) (n+1)).sigma fun k => Finset.range (excess m n k)
  let wt (b : RawRequest) : ℝ := (2:ℝ)^(1+(b.2.1:ℝ)-(s b.1:ℝ))
  have hdom : T.image Subtype.val ⊆ G := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hl,hh⟩ := hT a ha
    have hkn : rk a ≤ rh a := a.property.2.1
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr
      ⟨show rh a-h ≤ rk a by omega,show rk a<rh a+1 by omega⟩,Finset.mem_range.mpr a.property.2.2⟩⟩
  have hwt (a : Request m) :
      ((2:ℝ)^(s (rh a)-rk a-1))⁻¹ = wt a.val := by
    obtain ⟨hk,hkn,hz⟩ := a.property
    have hm : 0<target u c i (rh a) (rk a) := by
      change _ < m (rh a) (rk a) - 2*m (rh a) (rk a + 1) at hz
      change 0 < m (rh a) (rk a); omega
    have hrm : rk a+1 ≤ s (rh a) := target_room u i hD hc hsmall hk hkn (hbal _) hm
    dsimp [wt]; change ((2:ℝ)^(s (rh a)-rk a-1))⁻¹ = (2:ℝ)^(1+(rk a:ℝ)-s (rh a))
    rw [←Real.rpow_natCast,←Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    congr 1; rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]; ring
  have hcomp : ∑ a ∈ T,wt a.val ≤ ∑ b ∈ G,wt b := by
    rw [←Finset.sum_image (s := T) (f := wt) (g := Subtype.val) Subtype.val_injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hdom (fun _ _ _ => Real.rpow_nonneg (by norm_num) _)
  have hfull : ∑ b ∈ G,wt b ≤ ∑ n ∈ N,(2:ℝ)^(1+R)*c*u.demand i n (n-h) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    let n := rh a
    have hhn : h < n := (hT a ha).2
    let k := n-h
    have hk : 1≤k := by dsimp [k]; omega
    rw [Finset.sum_sigma]
    simp only [wt,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hh := level_cost (m n) (target_two_le u hc i n) n k (s n) hk (Nat.sub_le ..)
    apply hh.trans
    have hm := Nat.floor_le (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg
      (by norm_num : 0≤(2:ℝ)) (α i*n-k))) (u.nonneg i n k))
    change (m n k:ℝ) ≤ _ at hm
    have he : (1+(k:ℝ)-(s n:ℝ))+(α i*n-k) ≤ 1+R := by
      have hh := (abs_le.mp (hbal n)).1; linarith
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)] at hp
    calc (2:ℝ)^(1+(k:ℝ)-(s n:ℝ))*(m n k) ≤ _ :=
           mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)
         _ = ((2:ℝ)^(1+(k:ℝ)-s n)*2^(α i*n-k))*(c*u.demand i n k) := by ring
         _ ≤ _ := by
           simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp (mul_nonneg hc (u.nonneg i n k))
  have hsubset : N ⊆ Finset.Ioc h (N.sup id) := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Ioc.mpr ⟨(hT a ha).2,Finset.le_sup (f := id) hn⟩
  have hbudget : ∑ n ∈ N,u.demand i n (n-h) ≤ D :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ => u.nonneg ..)).trans (hD ..)
  rw [Finset.sum_congr rfl (fun a _ => hwt a)]
  apply hcomp.trans <| hfull.trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hbudget (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hc)

end UniqueSums
