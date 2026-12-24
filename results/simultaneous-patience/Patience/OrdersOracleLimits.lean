module
public import Patience.OrdersOracleGame
public import Patience.OrdersFieldSelectionCost

/-! # Size and field-work budgets along the actual selected factor recipe
Bounds are in the bit length of R, not in R. The field budget is for the
explicit two-rail Boolean arithmetic circuits; address/control is separate. -/
@[expose] public section
namespace Patience.Orders.Query
open FieldSearch

theorem size_two (f : Factor) : 2≤size f := by
  cases f with
  | two => decide
  | thirtySix => decide
  | paley j => have := Nat.one_le_pow (2*j+1) 3 (by decide); simp only [size]; omega

theorem length_width (fs : List Factor) : 2^fs.length ≤ width fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    simp only [List.length_cons,pow_succ',width]
    exact Nat.mul_le_mul (size_two f) ih

theorem recipe_length (A R : ℕ) (hR : 0<R) : (recipe A R).length≤Nat.log 2 R :=
  (Nat.le_log_iff_pow_le (by decide) hR.ne').2 ((length_width _).trans (recipe_fits A R hR))

theorem mem_copies {f : Factor} {s : List Factor} {n : ℕ} (hf : f∈copiesOf n s) : f∈s := by
  obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hf
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  exact h

theorem paley_in_exchange {t j m : ℕ} (h : Factor.paley t∈exchangeList j m) : t≤j+1 := by
  rcases List.mem_append.mp h with hl|hr
  · exact (show t=j+1 by simpa [baseList] using (mem_copies hl)).le
  · have ht : t=j := by simpa [raisedList] using (mem_copies hr)
    omega

theorem paley_in_record (R n j c t : ℕ) (h : Factor.paley t∈record R n j c) : t≤j+n := by
  induction n generalizing j c with
  | zero => simp [record] at h
  | succ n ih =>
    rw [record] at h
    rcases List.mem_append.mp h with hl|hr
    · have := paley_in_exchange hl; omega
    · have := ih _ _ hr; omega

theorem paley_in_recipe (A R : ℕ) {t : ℕ} (h : Factor.paley t ∈ recipe A R) : t ≤ lastLevel A R+1 := by
  rcases List.mem_append.mp h with hl|hr
  · simp at hl
  · have hh := paley_in_record _ _ _ _ _ hr
    exact (by simpa only [Nat.zero_add] using hh : t≤depth A R).trans (Nat.findGreatest_le _)

theorem field_size_in_recipe (A R : ℕ) {t : ℕ} (h : Factor.paley t∈recipe A R) :
    3^(2*t+1)≤27*(inputLength R)^(A+1) :=
  (Nat.pow_le_pow_right (by decide : 0<3) (by have := paley_in_recipe A R h; omega :
    2*t+1≤2*(lastLevel A R+1)+1)).trans (fields_poly_bits A R (le_refl _))

/-- Gate counts of the genuine ternary-word modulus tester and square
circuit are polynomial in the cardinality Q, not exponential in Q. -/
theorem field_gates_cap (a B : ℕ) (h : 3^a≤B) :
    Gates.modulusBudget a+Gates.squareBudget a ≤ 2000*(B+1)^7 := by
  have ha : a≤3^a := (Nat.lt_pow_self (by decide : 1<3)).le
  have hab := ha.trans h
  unfold Gates.modulusBudget Gates.splitBudget Gates.productBudget Gates.squareBudget
  calc
    _ ≤ B*(B*(B*(B*((B+1)*((B+1)*24+12)+2)+1)+1))+
      B*(B*((2*B+1)*((2*B+1)*48+30)+1)+1) := by gcongr
    _ ≤ _ := by obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.zero_le B); simp only [Nat.zero_add]; nlinarith only [Nat.zero_le (d^7),Nat.zero_le (d^6),Nat.zero_le (d^5),Nat.zero_le (d^4),Nat.zero_le (d^3),Nat.zero_le (d^2),Nat.zero_le d]

theorem field_gates_in_recipe (A R : ℕ) {j : ℕ} (h : Factor.paley j∈recipe A R)
    (x y : Option (Word (2*j+1))) :
    (Gates.countedBit (2*j+1) x y).2 ≤ 2000*(27*inputLength R^(A+1)+1)^7 :=
  (Gates.countedBit_spec _ _ _).2.trans (field_gates_cap _ _ (field_size_in_recipe A R h))

end Patience.Orders.Query
