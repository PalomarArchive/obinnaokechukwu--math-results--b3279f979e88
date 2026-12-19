module

public import GraphSpectrum.Duality.Separation

@[expose] public section

/-!
# The integral constraint cone (Appendix A)

For the rational price a/b we put p = bU and q = aV. The expression
`aug p q x y` collects all constraints of the second kind into a single
auxiliary factor z; the summand t stabilizes equality of formal differences.
The underlying comparison order is **not** assumed cancellative.
-/

noncomputable section
namespace GraphSpectrum.Duality

variable {R : Type*} [CommSemiring R] [PartialOrder R]

structure Laws (R : Type*) [CommSemiring R] [PartialOrder R] : Prop where
  add : ∀ {x y u v : R}, x ≤ y → u ≤ v → x + u ≤ y + v
  mul : ∀ {x y : R}, x ≤ y → ∀ z : R, z * x ≤ z * y
  bot : ∀ x : R, 0 ≤ x
  bound : ∀ x : R, ∃ n : ℕ, x ≤ n
  nat : ∀ {m n : ℕ}, (m : R) ≤ n → m ≤ n
  unit : ∀ x : R, x ≠ 0 → 1 ≤ x

def aug (p q x y : R) : Prop := ∃ z t : R, x + p*z + t ≤ y + q*z + t

theorem aug_of_le {x y : R} (h : x ≤ y) (p q : R) : aug p q x y := ⟨0, 0, by simpa⟩

theorem aug_price (p q z : R) : aug p q (q*z) (p*z) := ⟨z, 0, by rw [add_comm (q*z)]⟩

theorem data (l : Laws R) {p q : R} (h : ¬ aug p q 1 0) : OrderData (aug p q) where
  refl _ := aug_of_le le_rfl p q
  trans := by
    rintro x y w ⟨z,t,h₁⟩ ⟨z',t',h₂⟩
    refine ⟨z+z', y+t+t', ?_⟩
    convert l.add h₁ h₂ using 1 <;> ring
  add := by
    rintro x y u v ⟨z,t,h₁⟩ ⟨z',t',h₂⟩
    refine ⟨z+z', t+t', ?_⟩
    convert l.add h₁ h₂ using 1 <;> ring
  cancel := by
    rintro x y u ⟨z,t,ht⟩
    refine ⟨z, u+t, ?_⟩
    convert ht using 1 <;> ring
  mul := by
    rintro x y ⟨z,t,ht⟩ w
    refine ⟨w*z, w*t, ?_⟩
    convert l.mul ht w using 1 <;> ring
  bot x := aug_of_le (l.bot x) p q
  bound x := by
    obtain ⟨n, hn⟩ := l.bound x
    exact ⟨n, aug_of_le hn p q⟩
  proper := h
  unit x hx := aug_of_le (l.unit x hx) p q

/-- Reuse the same additive stabilizer, rather than paying for it k times. -/
private theorem amplify (l : Laws R) {x y t : R} (h : x + t ≤ y + t) (k : ℕ) :
    k*x + t ≤ k*y + t := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ k*x + (y + t) := by
        rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
        exact l.add le_rfl h
      _ ≤ _ := by
        convert l.add ih (le_refl y) using 1 <;> push_cast <;> ring

private theorem no_absorption (l : Laws R) (t : R) : ¬ (1 + t ≤ t) := by
  intro h
  obtain ⟨m,hm⟩ := l.bound t
  have h₁ : 1 + t ≤ 0 + t := by simpa using h
  have h₂ : (↑(m+1) : R) + t ≤ t := by simpa using amplify l h₁ (m+1)
  have h₃ : (↑(m+1) : R) ≤ (↑(m+1) : R) + t := by
    simpa using l.add (le_refl (↑(m+1) : R)) (l.bot t)
  exact (Nat.not_succ_le_self m) (l.nat (h₃.trans (h₂.trans hm)))

theorem conservative (l : Laws R) : ¬ aug (0 : R) 0 1 0 := by
  rintro ⟨z,t,h⟩
  exact no_absorption l t (by simpa using h)

/-- A rational price strictly below every certified ratio gives a proper
augmented order. The empty aggregate uses the order on numerals alone. -/
theorem strict (l : Laws R) {u v : R} (hv : v ≠ 0) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) {τ : ℝ} (hlt : (a : ℝ) / b < τ)
    (cert : ∀ (i j : ℕ) (z : R), 0 < i → 0 < j → z ≠ 0 →
      (j : R)*(u*z) ≤ (i : R)*(v*z) → τ ≤ (i : ℝ)/j) :
    ¬ aug (b*u) (a*v) 1 0 := by
  rintro ⟨z,t,h⟩
  by_cases hz : z = 0
  · exact no_absorption l t (by simpa [hz] using h)
  obtain ⟨m,hm⟩ := l.bound t
  have hvz : 1 ≤ v*z :=
    (l.unit v hv).trans (by simpa using l.mul (l.unit z hz) v)
  have ht : t ≤ m*(v*z) := hm.trans (by simpa using l.mul hvz m)
  have hd : (b*u)*z + t ≤ (a*v)*z + t := by
    have h₁ := l.add (l.add (l.bot 1) (le_refl (b*u*z))) (le_refl t)
    simpa using h₁.trans h
  have repeated : ∀ k : ℕ, (↑(k*b) : R)*(u*z) ≤ (↑(k*a+m) : R)*(v*z) := by
    intro k
    calc
      _ ≤ k*((b*u)*z) + t := by
        convert l.add (le_refl ((k : R)*((b*u)*z))) (l.bot t) using 1
        push_cast
        ring
      _ ≤ k*((a*v)*z) + t := amplify l hd k
      _ ≤ _ := by
        convert l.add (le_refl ((k : R)*((a*v)*z))) ht using 1
        push_cast
        ring
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hgap : 0 < τ*b - a := sub_pos.2 ((div_lt_iff₀ hb').1 hlt)
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) / (τ*b - a))
  have hkp : 0 < k := by
    have hkp' := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg m) hgap.le) hk
    exact_mod_cast hkp'
  have hden := Nat.mul_pos hkp hb
  have hnum := Nat.add_pos_left (Nat.mul_pos hkp ha) m
  have hp := (le_div_iff₀ (by exact_mod_cast hden : 0 < (↑(k*b) : ℝ))).1
    (cert _ _ z hnum hden hz (repeated k))
  push_cast at hp
  linarith [(div_lt_iff₀ hgap).1 hk]

end GraphSpectrum.Duality
