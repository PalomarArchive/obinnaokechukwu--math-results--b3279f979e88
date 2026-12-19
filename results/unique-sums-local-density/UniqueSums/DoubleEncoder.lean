module

public import UniqueSums.CoverageEncoder
public import UniqueSums.LocalDensity

@[expose] public section

/-! # Shift the same encoder, not just its density estimate
The odd-coordinate raw run is exactly twice the even-coordinate run on v/2.
Each fibre of this quotient has at most two words, cancelling the extra raw input bit. -/
namespace UniqueSums
open scoped BigOperators Classical

def parityOwner (j : ℕ) : Fin 2 := ⟨j%2,Nat.mod_lt _ (by decide)⟩
theorem owner0_iff (j : ℕ) : parityOwner j=0 ↔ j%2=0 := by simp [parityOwner,Fin.ext_iff]
theorem owner1_iff (j : ℕ) : parityOwner j=1 ↔ j%2=1 := by simp [parityOwner,Fin.ext_iff]
theorem parity_count (n : ℕ) : freeCount parityOwner 0 n=(n+1)/2 ∧ freeCount parityOwner 1 n=n/2 := by
  induction n with
  | zero => simp [freeCount]
  | succ n ih =>
    simp only [freeCount_succ,owner0_iff,owner1_iff,ih]
    split <;> split <;> omega

theorem parity_balanced (i : Fin 2) (n : ℕ) : |(freeCount parityOwner i n:ℝ)-(1/2:ℝ)*n|≤1 := by
  fin_cases i
  · change |(freeCount parityOwner 0 n:ℝ)-1/2*n|≤1
    rw [(parity_count n).1,abs_le]
    have h1 : ((n+1)/2:ℕ)*2≤n+1 := Nat.div_mul_le_self ..; have h2 : n≤((n+1)/2:ℕ)*2 := by omega
    have h1' : (((n+1)/2:ℕ):ℝ)*2≤n+1 := by exact_mod_cast h1
    have h2' : (n:ℝ)≤(((n+1)/2:ℕ):ℝ)*2 := by exact_mod_cast h2
    constructor <;> linarith
  · change |(freeCount parityOwner 1 n:ℝ)-1/2*n|≤1
    rw [(parity_count n).2,abs_le]
    have h1 : (n/2)*2≤n := Nat.div_mul_le_self ..; have h2 : n≤(n/2)*2+1 := by omega
    have h1' : ((n/2:ℕ):ℝ)*2≤n := by exact_mod_cast h1
    have h2' : (n:ℝ)≤((n/2:ℕ):ℝ)*2+1 := by exact_mod_cast h2
    constructor <;> linarith

theorem double_bit (v j : ℕ) : (2*v).testBit (j+1)=v.testBit j := by
  simpa [Nat.bit_false,two_mul] using Nat.testBit_bit_succ j false v
theorem double_bit_zero (v : ℕ) : (2*v).testBit 0=false := by simp [Nat.testBit_zero]

theorem raw_zero {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m} (E : BitSchedule o i m) : E.rawRun 0=0 := by
  have proj : projectWord o i 0=0 := by simp [projectWord,ownerOnes,ones,ofOnes,Finset.equivBitIndices_apply]
  apply Nat.eq_of_testBit_eq; intro j; rw [BitSchedule.rawRun,proj,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr; intro h; have H := (E.encode_bits _ _).mp h
  simp only [BitSchedule.writes,Nat.zero_testBit,Bool.false_eq_true] at H
  split at H
  · contradiction
  · obtain ⟨_,_,_,_,hz⟩:=H; exact hz

theorem half_image_card (U : Finset ℕ) : U.card≤2*(U.image (·/2)).card := by
  let f:=fun n : ℕ => (n/2,n%2)
  have inj : Function.Injective f := by
    intro a b eq
    have e1:=congrArg Prod.fst eq; have e2:=congrArg Prod.snd eq
    change a/2=b/2 at e1; change a%2=b%2 at e2; omega
  have H := Finset.card_le_card_of_injOn (s:=U) (t:=(U.image (·/2)) ×ˢ (Finset.range 2)) f
    (fun v hv => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv,Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩) inj.injOn
  simpa [Nat.mul_comm] using H

noncomputable def shiftedEncoder {m} (E : BitSchedule parityOwner 0 m) {η : ℝ} (sp : Sparse parityOwner 0 m η) :
    CoverEncoder parityOwner 1 (doubleSet E.outputs) η where
  run v:=2*E.rawRun (v/2)
  owned v j ho := by
    cases j with
    | zero => simp [owner1_iff] at ho
    | succ j =>
      have he : parityOwner j=0 := (owner0_iff _).mpr (by have := (owner1_iff _).mp ho; omega)
      rw [double_bit,E.raw_owned _ he,Nat.testBit_div_two]
  member v hv := by
    refine ⟨E.rawRun (v/2),E.asEncoder sp |>.member _ ?_,rfl⟩
    intro H; apply hv; intro j ho
    cases j with
    | zero => simp [owner1_iff] at ho
    | succ j =>
      have h := H j ((owner0_iff _).mpr (by have := (owner1_iff _).mp ho; omega))
      rwa [Nat.testBit_div_two] at h
  high N L hL hLN U hU hbad := by
    have hη : 0≤η := by simpa using sp 0 ∅ (by simp)
    cases N with
    | zero => omega
    | succ q =>
      let V:=U.image (·/2)
      have hq (v) (hv : v∈U) : v/2<2^q := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
        simpa [pow_succ] using Finset.mem_range.mp (hU hv)
      have Vlim : V⊆Finset.range (2^q) := by rintro z hz; obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz; exact Finset.mem_range.mpr (hq _ hv)
      have Vbad (z) (hz : z∈V) : highChange parityOwner 0 E.rawRun q L z := by
        obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
        obtain ⟨j,hj,ho,hb⟩:=hbad v hv
        cases j with
        | zero => rw [double_bit_zero] at hb; contradiction
        | succ j =>
          rw [double_bit] at hb
          exact ⟨j,by omega,fun h=>ho ((owner1_iff _).mpr (by have := (owner0_iff _).mp h; omega)),hb⟩
      by_cases h0 : q=0
      · subst q
        have empty : U=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
          intro v hv; obtain ⟨j,_,_,hz⟩:=Vbad _ (Finset.mem_image_of_mem (·/2) hv)
          have he : v/2=0 := by have hh:=hq _ hv; simpa using hh
          simp [he,raw_zero] at hz)
        rw [empty]; simp; positivity
      · have H := E.reservation_bad_bound sp q L (Nat.pos_of_ne_zero h0) hL V Vlim Vbad
        have HC : (U.card:ℝ)≤2*(V.card:ℝ) := by exact_mod_cast half_image_card U
        rw [pow_succ]; linarith only [HC,H]

end UniqueSums
