module

public import UniqueSums.Dyadic
public import Mathlib.Tactic

@[expose] public section

/-! # The two corner projections (Theorem 3)
A single local sum deficit controls how many low and high pairs are needed.  The two
opposite corners nevertheless feed one signed difference window, so they compete for capacity. -/
namespace UniqueSums
open scoped Classical
namespace Extremal

def PairUnique (A B : Set ℕ) := Set.InjOn (fun x : ℕ×ℕ=>x.1+x.2) (A ×ˢ B)

noncomputable def initial (A : Set ℕ) (n : ℕ) := (Finset.range (n+1)).filter (·∈A)
noncomputable def square (A B : Set ℕ) (n : ℕ) := initial A n ×ˢ initial B n
noncomputable abbrev P (A B : Set ℕ) (n : ℕ) := (square A B n).card
noncomputable abbrev D (A B : Set ℕ) (n : ℕ) := 2*n+1-P A B n
abbrev sigma (x : ℕ × ℕ) := x.1+x.2
abbrev delta (x : ℕ × ℕ) : ℤ := (x.1:ℤ)-x.2
@[simp] theorem mem_prefix {A : Set ℕ} {a n : ℕ} : a∈initial A n ↔ a≤n ∧ a∈A := by
  simp only [initial,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
@[simp] theorem mem_square {A B : Set ℕ} {x : ℕ×ℕ} {n : ℕ} :
    x∈square A B n ↔ (x.1≤n ∧ x.1∈A) ∧ x.2≤n ∧ x.2∈B := by
  simp [square]
theorem square_mono {A B : Set ℕ} {n m : ℕ} (h : n≤m) : square A B n⊆square A B m := by
  intro x hx; obtain ⟨⟨ha,hA⟩,hb,hB⟩:=mem_square.mp hx
  exact mem_square.mpr ⟨⟨ha.trans h,hA⟩,hb.trans h,hB⟩

theorem delta_inj {A B : Set ℕ} (hu : PairUnique A B) : Set.InjOn delta (A ×ˢ B) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨c,d⟩ ⟨hc,hd⟩ he
  change (a:ℤ)-b=(c:ℤ)-d at he
  have h' := @hu (a,d) ⟨ha,hd⟩ (c,b) ⟨hc,hb⟩ (show a+d=c+b by omega)
  have h1 := congrArg Prod.fst h'; have h2 := congrArg Prod.snd h'
  change a=c at h1; change d=b at h2; simp_all

theorem sigma_inj_square {A B : Set ℕ} (hu : PairUnique A B) (N : ℕ) : Set.InjOn sigma (square A B N) := by
  intro a ha b hb; have h1 := mem_square.mp ha; have h2 := mem_square.mp hb
  exact hu ⟨h1.1.2,h1.2.2⟩ ⟨h2.1.2,h2.2.2⟩

theorem image_subset (A B : Set ℕ) (N : ℕ) :
    (square A B N).image sigma⊆Finset.range (2*N+1) := by
  rintro j hj; obtain ⟨v,h,rfl⟩:=Finset.mem_image.mp hj
  have hm:=mem_square.mp h; apply Finset.mem_range.mpr; dsimp only [sigma]; omega

theorem pair_bound {A B : Set ℕ} (hu : PairUnique A B) (N : ℕ) : P A B N≤2*N+1 := by
  have h := Finset.card_le_card (image_subset A B N)
  simpa only [Finset.card_range,Finset.card_image_of_injOn (sigma_inj_square hu N)] using h

private theorem interval_captured {A B : Set ℕ} (hu : PairUnique A B) (N : ℕ) (W : Finset ℕ)
    (T : Finset (ℕ×ℕ)) (hW : W⊆Finset.range (2*N+1))
    (hrep : ∀ x ∈ square A B N,sigma x∈W → x∈T) : W.card≤T.card+D A B N := by
  let I := (square A B N).image sigma
  have hI : I.card=P A B N := Finset.card_image_of_injOn (sigma_inj_square hu N)
  have hmiss : (W \ I).card≤D A B N := by
    apply le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff_left I hW)) ?_
    rw [Finset.card_sdiff_of_subset (image_subset A B N),Finset.card_range,hI]
  have hit : (W ∩ I).card ≤ T.card := by
    apply le_trans (b:=(T.image sigma).card) _ Finset.card_image_le
    apply Finset.card_le_card
    intro x hx; obtain ⟨hw,hi⟩:=Finset.mem_inter.mp hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨a,hrep a ha hw,rfl⟩
  have H := Finset.card_sdiff_add_card_inter W I; omega

noncomputable def cross {A B : Set ℕ} (t : ℕ) := (square A B t).filter (fun x=>t<sigma x)

theorem corner_bounds {A B : Set ℕ} (hu : PairUnique A B) {N t : ℕ} (ht : 2*t<N) :
    t+1≤P A B t+D A B N ∧ P A B t≤t+D A B N ∧ (cross (A:=A) (B:=B) t).card≤2*D A B N := by
  classical
  let S:=square A B t
  let T:=(square A B N).filter fun x=>N-t≤x.1 ∧ N-t≤x.2
  let U:=S.filter fun x=>sigma x≤t
  have hl : t+1≤U.card+D A B N := by
    have h := interval_captured hu N (Finset.range (t+1)) U (Finset.range_mono (by omega)) (by
      intro x hx hj; have hh := Finset.mem_range.mp hj; dsimp only [sigma] at hh
      have hm:=mem_square.mp hx
      exact Finset.mem_filter.mpr ⟨mem_square.mpr ⟨⟨by omega,hm.1.2⟩,by omega,hm.2.2⟩,by dsimp [sigma]; omega⟩)
    simpa using h
  have hh : t+1≤T.card+D A B N := by
    have h:=interval_captured hu N (Finset.Icc (2*N-t) (2*N)) T (by
      intro n hn; have := Finset.mem_Icc.mp hn; apply Finset.mem_range.mpr; omega) (by
      intro x hx hj; have hm:=mem_square.mp hx; have hb:=Finset.mem_Icc.mp hj; dsimp only [sigma] at hb
      exact Finset.mem_filter.mpr ⟨hx,by omega,by omega⟩)
    rw [Nat.card_Icc,show 2*N+1-(2*N-t)=t+1 by omega] at h; exact h
  have HD : Disjoint S T := by
    apply Finset.disjoint_left.mpr; intro x hx hy; obtain ⟨_,h1,_⟩:=Finset.mem_filter.mp hy
    have h2 := (mem_square.mp hx).1.1; omega
  have hcomp : S.card+T.card≤2*t+1 := by
    have h:=Finset.card_le_card_of_injOn (s:=S∪T) (t:=Finset.Icc (-(t:ℤ)) (t:ℤ)) delta (by
      intro x hx; obtain hx|hx:=Finset.mem_union.mp hx
      · have hm:=mem_square.mp hx; apply Finset.mem_Icc.mpr; dsimp [delta]; omega
      · obtain ⟨hx,h1,h2⟩:=Finset.mem_filter.mp hx; have hm:=mem_square.mp hx
        apply Finset.mem_Icc.mpr; dsimp [delta]; omega)
      ((delta_inj hu).mono (by intro x hx; obtain h|h:=Finset.mem_union.mp hx
                               · have hm:=mem_square.mp h; exact ⟨hm.1.2,hm.2.2⟩
                               · have hm:=mem_square.mp (Finset.mem_filter.mp h).1; exact ⟨hm.1.2,hm.2.2⟩))
    rw [Finset.card_union_of_disjoint HD,Int.card_Icc] at h
    omega
  have hsub : U.card≤S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hpart := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun x => sigma x≤t)
  change t+1≤S.card+_ ∧ S.card≤t+_ ∧ _≤_
  have hpart' : U.card+(cross (A:=A) (B:=B) t).card=S.card := by
    simpa only [U,cross,S,not_le] using hpart
  omega

end Extremal
end UniqueSums
