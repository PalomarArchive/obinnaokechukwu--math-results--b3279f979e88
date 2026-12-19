module

public import UniqueSums.PrescribedWord

@[expose] public section

/-! # Exact realization of each reserved top block
The produced natural is below the requested height, has the prescribed top word,
and is positive because an actual input switch is on. Distinct copies at one height
have disjoint outputs, not merely formal request identifiers. -/
namespace UniqueSums
open scoped Classical
namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ}
local notation "s" => freeCount o i
local notation "p" => fun a : Request m => switchBit o i (reqTop a)
local notation "d" => reqLabelLen (m:=m) s
local notation "addr" => address (o:=o) (i:=i)
variable (E : BitSchedule o i m)

theorem conflicting_active {a b : Request m} {v : ℕ} (ha : E.active v a) (hb : E.active v b)
    {j : ℕ} (hla : p a≤j) (hra : j<rh a) (hlb : p b≤j) (hrb : j<rh b) : a=b := by
  by_contra he
  exact Finset.disjoint_left.mp (E.active_separate he ha hb) (Finset.mem_Ico.mpr ⟨hla,hra⟩)
    (Finset.mem_Ico.mpr ⟨hlb,hrb⟩)

theorem encode_top {a : Request m} {v j : ℕ} (ha : E.active v a) (ht : reqTop a≤j) (hn : j<rh a) :
    (E.encode v).testBit j=v.testBit (addr a j) := by
  by_cases ho : o j=i
  · simpa [address,ho] using E.encode_free v ho
  apply Bool.eq_iff_iff.mpr; rw [E.encode_bits]
  simp only [writes,ite_eq_right ho,address]
  constructor
  · rintro ⟨b,hb,ltb,hnb,hv⟩
    have ha' := (E.top_geometry a).1; have hb' := (E.top_geometry b).1
    obtain rfl := E.conflicting_active ha hb (le_trans ha'.le ht) hn (le_trans hb'.le ltb) hnb
    exact hv
  · intro hv; exact ⟨a,ha,ht,hn,hv⟩

theorem word_out_bounded (a : Request m) (y : ℕ) : E.encode (E.wordInput a y)<2^(rh a) := by
  apply nat_lt_two_pow_of_high_zero; intro j hj
  apply Bool.eq_false_iff.mpr; intro hw
  have hw := (E.encode_bits _ _).mp hw
  by_cases ho : o j=i
  · simp only [writes,ite_eq_left ho,E.word_bounded a y (freeCount_mono o i hj),Bool.false_eq_true] at hw
  simp only [writes,ite_eq_right ho] at hw
  obtain ⟨b,hb,ht,hr,_⟩ := hw
  by_cases hp : rh a≤p b
  · have hz := E.word_bounded a y (freeCount_mono o i hp)
    have hon := hb.2; rw [hz] at hon; contradiction
  · have hta := E.top_geometry a
    have hkn := a.property.1
    have ha := E.word_active a y
    have hh : a=b := E.conflicting_active ha hb (j:=rh a-1)
      (by have := hta.1; have := hta.2.2.2.2; omega)
      (by have := hta.1; have := hta.2.2.2.2; omega) (by omega) (by omega)
    subst b; omega

theorem word_positive (a : Request m) (y : ℕ) : 0<E.encode (E.wordInput a y) := by
  have h := E.encode_free (E.wordInput a y) (E.top_geometry a).2.1
  have h' := (E.word_active a y).2
  by_contra! hz; have he := Nat.eq_zero_of_le_zero hz
  rw [he] at h; simp [h'] at h

theorem word_quotient (a : Request m) {y : ℕ} (hy : y<2^(rk a)) :
    E.encode (E.wordInput a y)/2^(reqTop a)=y := by
  have he : reqTop a+rk a=rh a := Nat.sub_add_cancel a.property.2.1
  apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_div_two_pow]
  by_cases hj : j<rk a
  · have ht : reqTop a≤j+reqTop a := by omega
    have hn : j+reqTop a<rh a := by omega
    rw [E.encode_top (E.word_active a y) ht hn,E.word_data a y ht hn]
    simp
  · have hN : rh a≤j+reqTop a := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (E.word_out_bounded a y)
          (Nat.pow_le_pow_right (by decide) hN)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy
          (Nat.pow_le_pow_right (by decide) (by omega : rk a≤j)))]

/-- Equal output words agree on every input rank used by a request below height n. -/
theorem input_eq_below {n v w : ℕ} (he : E.encode v=E.encode w) {l : ℕ} (hl : l<s n) :
    v.testBit l=w.testBit l := by
  obtain ⟨j,_,ho,hj⟩ := rank_surject_below o i n l hl
  simpa [E.encode_free v ho,E.encode_free w ho,hj] using congrArg (fun z : ℕ => z.testBit j) he

theorem same_height_unique {a b : Request m} (hh : rh a=rh b) {u v : ℕ} (ha : E.active u a)
    (hb : E.active v b) (he : E.encode u=E.encode v) : a=b := by
  obtain ⟨hp,ho,_,hd,ht⟩:=E.top_geometry b
  have hs := free_strict o ho (lt_trans hp ht)
  have hcopy : E.active u b := by
    refine ⟨?_,?_⟩
    · calc u%2^(d b)=v%2^(d b) := by
             apply Nat.eq_of_testBit_eq; intro j; by_cases hj : j<d b
             · have hv := E.input_eq_below (n:=rh b) he (show j<s (rh b) by dsimp only at *; omega)
               simp [Nat.testBit_mod_two_pow,hj,hv]
             · simp [Nat.testBit_mod_two_pow,hj]
           _ = _ := hb.1
    · rw [E.input_eq_below he hs]; exact hb.2
  have hta := E.top_geometry a
  exact E.conflicting_active ha hcopy (j:=rh a-1)
    (by have := hta.1; have := hta.2.2.2.2; omega)
    (by have := hta.1; have := hta.2.2.2.2; omega) (by omega) (by omega)

end BitSchedule
end UniqueSums
