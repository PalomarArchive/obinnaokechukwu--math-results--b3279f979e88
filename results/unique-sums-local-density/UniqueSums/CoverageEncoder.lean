module

public import UniqueSums.ReservationCoverage

@[expose] public section

/-! # An interface shared by the general schedule and its shift by one bit
A raw encoder preserves its owned input positions. Words with any new high digit are rare.
This interface does not identify the shifted coordinate with an independently made encoder. -/
namespace UniqueSums
open scoped BigOperators Classical

def ownerSilent {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (v : ℕ) := ∀ j,o j=i → v.testBit j=false

structure CoverEncoder {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (A : Set ℕ) (η : ℝ) where
  run : ℕ→ℕ
  owned : ∀ v j, o j=i → (run v).testBit j=v.testBit j
  member : ∀ v,¬ownerSilent o i v → run v∈A
  high : ∀ N L : ℕ, 0<L → L≤N → ∀ U : Finset ℕ,U⊆Finset.range (2^N) →
    (∀ v∈U,highChange o i run N L v) → (U.card:ℝ)≤(2:ℝ)^N*L*η

noncomputable def BitSchedule.asEncoder {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m} (E : BitSchedule o i m)
    {η : ℝ} (sp : Sparse o i m η) : CoverEncoder o i E.outputs η where
  run := E.rawRun
  owned v j hj := E.raw_owned v hj
  member v h := by
    have ht : 0<E.rawRun v := by
      by_contra! H; apply h; intro j hj
      have hh:=E.raw_owned v hj; rw [Nat.eq_zero_of_le_zero H] at hh; simpa using hh.symm
    exact ⟨ht,projectWord o i v,rfl⟩
  high N L hL hn U hU hb := E.reservation_bad_bound sp _ _ (by omega) hL _ hU hb

theorem silent_word_count {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (N : ℕ) (U : Finset ℕ)
    (hU : U⊆Finset.range (2^N)) (H : ∀ v∈U,ownerSilent o i v) :
    U.card≤2^(N-freeCount o i N) := by
  apply points_avoiding_fixed_bits _ _ (freeBelow o i N) (Finset.filter_subset ..) hU
  intro v hv w hw j hj; have hn := (Finset.mem_filter.mp hj).2
  exact (H v hv j hn).trans (H w hw j hn).symm

theorem small_edit {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {A : Set ℕ} {η : ℝ}
    (E : CoverEncoder o i A η) (N L v : ℕ) (h : ¬highChange o i E.run N L v) :
    E.run v≤rawPiece o i v+2^(N-L) := by
  classical
  let W:=ones (E.run v); let F:=ownerOnes o i v; let D:=W \ F
  have hsub : F⊆W := by
    intro j hj; obtain ⟨hbit,ho⟩:=Finset.mem_filter.mp hj; rw [bit_one_iff,E.owned _ _ ho]; exact (bit_one_iff ..).mp hbit
  have hD (j) (hj : j∈D) : j<N-L := by
    obtain ⟨hW,hF⟩:=Finset.mem_sdiff.mp hj
    have ho : o j≠i := by
      intro he; apply hF; apply Finset.mem_filter.mpr; refine ⟨?_,he⟩
      rw [bit_one_iff,←E.owned _ _ he]; exact (bit_one_iff ..).mp hW
    by_contra! hge; exact h ⟨j,hge,ho,(bit_one_iff ..).mp hW⟩
  have cap : ofOnes D<2^(N-L) := by
    apply nat_lt_two_pow_of_high_zero; intro j hj
    apply Bool.eq_false_iff.mpr; intro H; exact (hD j ((ofOnes_bit ..).mp H)).not_ge hj
  have split : ofOnes D+ofOnes F=ofOnes W := Finset.sum_sdiff hsub
  have recover : ofOnes W=E.run v := Finset.equivBitIndices.symm_apply_apply _
  change _≤ofOnes F+_
  omega

def sumFamily {r : ℕ} (A : Fin r→Set ℕ) := Set.range fun v : (i : Fin r)→A i => ∑ i,(v i).val

theorem finite_coverage {r : ℕ} (A : Fin r→Set ℕ) (o : ℕ→Fin r) {η : ℝ} (he : 0≤η)
    (E : ∀ i,CoverEncoder o i (A i) η) (hu : UniqueSumsFamily A) {N L X : ℕ}
    (hX : X≤2^N) (hL : 0<L) (hLN : L≤N) (hs : ∀ i,L≤freeCount o i N) :
    (X:ℝ) ≤ (((Finset.range X).filter (·∈sumFamily A)).card:ℝ)+
      r*(2:ℝ)^(N-L)+r*((2:ℝ)^(N-L)+(2:ℝ)^N*L*η) := by
  classical
  let U:=Finset.range (X-r*2^(N-L))
  let ok (v : ℕ):=∀ i,¬ownerSilent o i v ∧ ¬highChange o i (E i).run N L v
  let G:=U.filter ok; let B:=U \ G
  have hU : U⊆Finset.range (2^N) := Finset.range_mono ((Nat.sub_le ..).trans hX)
  let out (v : ℕ):=∑ i,(E i).run v
  have img (v) (hv : v∈G) : out v∈(Finset.range X).filter (·∈sumFamily A) := by
    obtain ⟨hv',H⟩:=Finset.mem_filter.mp hv
    have hx := Finset.mem_range.mp hv'
    have mem (i) := (E i).member v (H i).1
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>small_edit (E i) N L v (H i).2)
    simp only [Finset.sum_add_distrib,raw_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [out]; omega),⟨fun i=>⟨_,mem i⟩,rfl⟩⟩
  have inj : Set.InjOn out (G : Set ℕ) := by
    intro v hv w hw eq
    let a : (i : Fin r)→A i := fun i=>⟨_,(E i).member v ((Finset.mem_filter.mp hv).2 i).1⟩
    let b : (i : Fin r)→A i := fun i=>⟨_,(E i).member w ((Finset.mem_filter.mp hw).2 i).1⟩
    have H : a=b := hu (show (∑ i,(a i).val)=(∑ i,(b i).val) from eq)
    apply Nat.eq_of_testBit_eq; intro j
    have HH : (E (o j)).run v=(E (o j)).run w := congrArg Subtype.val (congrFun H (o j))
    rw [←(E _).owned v j rfl,←(E _).owned w j rfl,HH]
  have good:=Finset.card_le_card_of_injOn out img inj
  let ev (v : ℕ) (i : Fin r) := ownerSilent o i v ∨ highChange o i (E i).run N L v
  have bad : (B.card:ℝ)≤r*((2:ℝ)^(N-L)+(2:ℝ)^N*L*η) := by
    apply finite_event_cover B ev (fun _ => (2:ℝ)^(N-L)+(2:ℝ)^N*L*η)
    · intro v hv; obtain ⟨hvu,hvG⟩:=Finset.mem_sdiff.mp hv
      by_contra! H; apply hvG; exact Finset.mem_filter.mpr ⟨hvu,fun i=>not_or.mp (H i)⟩
    · intro i T ht hev
      let S:=T.filter (ownerSilent o i); let P:=T \ S
      have into := (ht.trans (Finset.sdiff_subset (t:=G))).trans hU
      have hS:=silent_word_count o i N S ((Finset.filter_subset ..).trans into) (fun _ h=>(Finset.mem_filter.mp h).2)
      have hP:=(E i).high N L hL hLN P ((Finset.sdiff_subset).trans into) (fun v h => by
        obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp h
        exact (hev v hv).resolve_left (fun s=>hn (Finset.mem_filter.mpr ⟨hv,s⟩)))
      have split : P.card+S.card=T.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
      have card := hS.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hs i) _))
      have card' : (S.card:ℝ)≤(2:ℝ)^(N-L) := by exact_mod_cast card
      have hsplit : (P.card:ℝ)+S.card=T.card := by exact_mod_cast split
      linarith
    · intro T _; rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (by simpa using Finset.card_le_univ T : T.card≤r)
  have hsplit : B.card+G.card=U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have hcut : X≤B.card+G.card+r*2^(N-L) := by rw [hsplit]; dsimp [U]; simp; omega
  have hcut' : (X:ℝ)≤(B.card:ℝ)+G.card+r*(2:ℝ)^(N-L) := by exact_mod_cast hcut
  have good' : (G.card:ℝ)≤(((Finset.range X).filter (·∈sumFamily A)).card:ℝ) := by exact_mod_cast good
  linarith
end UniqueSums
