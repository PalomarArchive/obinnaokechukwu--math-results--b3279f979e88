module

public import UniqueSums.CornerCounts

@[expose] public section

/-! # The threshold-crossing budget
Instead of estimating two scales independently, sum the cost of the *same pair* at all
thresholds. The number of thresholds it crosses is its smaller coordinate exactly. -/
namespace UniqueSums.Extremal
open scoped BigOperators Classical

theorem initial_mono (A : Set ℕ) {y s : ℕ} (h : y≤s) : initial A y⊆initial A s := by
  intro a ha; have hh:=mem_prefix.mp ha; exact mem_prefix.mpr ⟨hh.1.trans h,hh.2⟩

theorem crossing_budget {A B : Set ℕ} (hu : PairUnique A B) (N s y : ℕ) (hs : 4*s≤N)
    (hy : y≤s) :
    y*((initial A s).card-(initial A y).card)*((initial B s).card-(initial B y).card)≤4*s*D A B N := by
  classical
  let Y:=initial A s \ initial A y
  let Z:=initial B s \ initial B y
  let T:=Y ×ˢ Z
  let cond := fun (x : ℕ×ℕ) (t : ℕ) => max x.1 x.2≤t ∧ t<sigma x
  let w := fun (x : ℕ×ℕ) (t : ℕ) => if cond x t then 1 else 0
  have bounds (x) (hx : x∈T) :
      (y<x.1 ∧ x.1≤s ∧ x.1∈A) ∧ y<x.2 ∧ x.2≤s ∧ x.2∈B := by
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hx
    obtain ⟨ha, ha'⟩:=Finset.mem_sdiff.mp ha
    obtain ⟨hb, hb'⟩:=Finset.mem_sdiff.mp hb
    obtain ⟨hua,ha⟩:=mem_prefix.mp ha; obtain ⟨hub,hb⟩:=mem_prefix.mp hb
    refine ⟨⟨?_,hua,ha⟩,?_,hub,hb⟩
    · by_contra! hn; exact ha' (mem_prefix.mpr ⟨hn,ha⟩)
    · by_contra! hn; exact hb' (mem_prefix.mpr ⟨hn,hb⟩)
  have row (x) (hx : x∈T) : y≤∑ t∈Finset.range (2*s),w x t := by
    obtain ⟨⟨hya,ha,_⟩,hyb,hb,_⟩:=bounds x hx
    have he : (Finset.range (2*s)).filter (cond x)=Finset.Ico (max x.1 x.2) (sigma x) := by
      ext t; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,cond,sigma]; omega
    have hc : (∑ t∈Finset.range (2*s),w x t)=((Finset.range (2*s)).filter (cond x)).card := (Finset.card_filter _ _).symm
    rw [hc,he,Nat.card_Ico]; dsimp [sigma]; omega
  have col (t) (ht : t∈Finset.range (2*s)) : ∑ x∈T,w x t≤2*D A B N := by
    have hcut := (corner_bounds hu (N:=N) (t:=t) (by have := Finset.mem_range.mp ht; omega)).2.2
    have hc : (∑ x∈T,w x t)=(T.filter (fun x=>cond x t)).card := (Finset.card_filter _ _).symm
    rw [hc]
    apply le_trans _ hcut; apply Finset.card_le_card
    intro x hx; obtain ⟨hT,hmax,habove⟩:=Finset.mem_filter.mp hx
    obtain ⟨⟨_,_,ha⟩,_,_,hb⟩:=bounds x hT
    exact Finset.mem_filter.mpr ⟨mem_square.mpr ⟨⟨(le_max_left ..).trans hmax,ha⟩,(le_max_right ..).trans hmax,hb⟩,habove⟩
  have H : (∑ _∈T,y) ≤ ∑ _∈Finset.range (2*s),2*D A B N := by
    calc _ ≤ _ := Finset.sum_le_sum row
         _ = _ := Finset.sum_comm
         _ ≤ _ := Finset.sum_le_sum col
  simp only [Finset.sum_const,smul_eq_mul,Finset.card_range,T,Finset.card_product,Y,Z,
    Finset.card_sdiff_of_subset (initial_mono A hy),Finset.card_sdiff_of_subset (initial_mono B hy)] at H
  nlinarith only [H]

end UniqueSums.Extremal
