module
public import Patience.OrdersTernaryLookupMachine

/-! # Restored physical lookup equals lower and monicCoeff
The time bound is in unary index symbols and coefficient symbols; no
binary-index conversion is assumed or counted. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryLookupMachine

def peekValue (monic : Bool) (tail : List K) : K :=
  tail.head?.getD (if monic then 1 else 0)

def coefficient (monic : Bool) (xs : List K) (i : ℕ) : K :=
  xs[i]?.getD (if monic && decide (i=xs.length) then 1 else 0)

def lookupPrice (a i : ℕ) := i+4*min i a+4

theorem lookupPrice_le (a i : ℕ) : lookupPrice a i ≤ i+4*a+4 := by
  have h : min i a≤a := min_le_right _ _
  unfold lookupPrice
  omega

theorem prefix_case (monic : Bool) (pre tail : List K) :
    run (5*pre.length+4) (start monic (pre++tail) (unary pre.length)) =
      ⟨.done,pre++tail,[],[],[peekValue monic tail]⟩ := by
  let a := peekValue monic tail
  have h0 : run (3*pre.length) (start monic (pre++tail) (unary pre.length)) =
      ⟨.seek monic,tail,[],pre.reverse,[]⟩ := by
    simpa only [start,List.append_nil] using scan pre tail [] [] [] monic
  have h1 : run 2 ⟨.seek monic,tail,[],pre.reverse,[]⟩ =
      ⟨.restore a,tail,[],pre.reverse,[]⟩ := by cases tail <;> rfl
  have h2 : run (2*pre.length+2) ⟨.restore a,tail,[],pre.reverse,[]⟩ =
      ⟨.done,pre++tail,[],[],[a]⟩ := by
    simpa only [List.length_reverse,List.reverse_reverse] using restore tail pre.reverse [] a
  rw [show 5*pre.length+4=3*pre.length+2+(2*pre.length+2) by omega]
  exact join (join h0 h1) h2

theorem overshoot_case (monic : Bool) (xs : List K) (extra : ℕ) :
    run (5*xs.length+extra+5) (start monic xs (unary (xs.length+1+extra))) =
      ⟨.done,xs,[],[],[0]⟩ := by
  have hi : unary (xs.length+1+extra)=unary xs.length++()::unary extra := by
    unfold unary
    rw [Nat.add_assoc,List.replicate_add,show 1+extra=extra+1 by omega,List.replicate_succ]
  have h0 : run (3*xs.length) (start monic xs (unary (xs.length+1+extra))) =
      ⟨.seek monic,[],()::unary extra,xs.reverse,[]⟩ := by
    simpa only [start,List.append_nil,hi] using scan xs [] [] [] (()::unary extra) monic
  have h1 : run 2 ⟨.seek monic,[],()::unary extra,xs.reverse,[]⟩ =
      ⟨.discardIndex,[],unary extra,xs.reverse,[]⟩ := rfl
  have h2 : run (extra+1) ⟨.discardIndex,[],unary extra,xs.reverse,[]⟩ =
      ⟨.restore 0,[],[],xs.reverse,[]⟩ := by
    simpa only [unary,List.length_replicate] using discard [] xs.reverse [] (unary extra)
  have h3 : run (2*xs.length+2) ⟨.restore 0,[],[],xs.reverse,[]⟩ = ⟨.done,xs,[],[],[0]⟩ := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using restore [] xs.reverse [] 0
  rw [show 5*xs.length+extra+5=3*xs.length+2+(extra+1)+(2*xs.length+2) by omega]
  exact join (join (join h0 h1) h2) h3

theorem peek_drop (monic : Bool) (xs : List K) (i : ℕ) (h : i≤xs.length) :
    peekValue monic (xs.drop i)=coefficient monic xs i := by
  unfold peekValue coefficient
  rw [List.head?_drop]
  cases he : xs[i]? with
  | none =>
    have hi := List.getElem?_eq_none_iff.mp he
    have hh : i=xs.length := by omega
    simp [hh]
  | some x => rfl

theorem lookup_word (monic : Bool) (xs : List K) (i : ℕ) :
    run (lookupPrice xs.length i) (start monic xs (unary i)) =
      ⟨.done,xs,[],[],[coefficient monic xs i]⟩ := by
  by_cases hi : i≤xs.length
  · have hl : (xs.take i).length=i := by simp [Nat.min_eq_left hi]
    have hp := prefix_case monic (xs.take i) (xs.drop i)
    rw [hl,List.take_append_drop,peek_drop monic xs i hi] at hp
    unfold lookupPrice
    rw [Nat.min_eq_left hi,show i+4*i+4=5*i+4 by omega]
    exact hp
  · let extra := i-(xs.length+1)
    have he : xs.length+1+extra=i := by dsimp [extra]; omega
    have hf : coefficient monic xs i=0 := by
      unfold coefficient
      have hne : i ≠ xs.length := by omega
      rw [List.getElem?_eq_none (by omega)]
      simp [hne]
    have hg := overshoot_case monic xs extra
    rw [he] at hg
    unfold lookupPrice
    rw [Nat.min_eq_right (by omega),hf]
    rw [show i+4*xs.length+4=5*xs.length+extra+5 by omega]
    exact hg

theorem coefficient_source {a : ℕ} (monic : Bool) (w : Word a) (i : ℕ) :
    coefficient monic (TernaryIterator.encode w) i =
      (if monic then monicCoeff w i else lower w i) := by
  have hl : (TernaryIterator.encode w).length=a := TernaryIterator.encode_length w
  unfold coefficient monicCoeff lower
  by_cases hi : i<a
  · have hg : i<(TernaryIterator.encode w).length := by rwa [hl]
    have he : i≠a := by omega
    rw [List.getElem?_eq_getElem hg,hl]
    simp [hi,he]
    exact TernaryIterator.encode_get w ⟨i,hi⟩
  · have hg : (TernaryIterator.encode w).length ≤ i := by omega
    rw [List.getElem?_eq_none hg,hl]
    cases monic <;> simp [hi]

/-- Exact original coefficient functions and physical preservation of the
input word; no cost is assigned to abstract finite-function application. -/
theorem source_lookup {a : ℕ} (monic : Bool) (w : Word a) (i : ℕ) :
    let xs := TernaryIterator.encode w
    run (lookupPrice a i) (start monic xs (unary i)) =
      ⟨.done,xs,[],[],[if monic then monicCoeff w i else lower w i]⟩ := by
  intro xs
  have h := lookup_word monic xs i
  have he : xs.length=a := TernaryIterator.encode_length w
  rw [he,show coefficient monic xs i=_ from coefficient_source monic w i] at h
  exact h

theorem lower_lookup {a : ℕ} (w : Word a) (i : ℕ) :
    run (lookupPrice a i) (start false (TernaryIterator.encode w) (unary i)) =
      ⟨.done,TernaryIterator.encode w,[],[],[lower w i]⟩ := source_lookup false w i

theorem monic_lookup {a : ℕ} (w : Word a) (i : ℕ) :
    run (lookupPrice a i) (start true (TernaryIterator.encode w) (unary i)) =
      ⟨.done,TernaryIterator.encode w,[],[],[monicCoeff w i]⟩ := source_lookup true w i

end Patience.Orders.FieldSearch.TernaryLookupMachine
