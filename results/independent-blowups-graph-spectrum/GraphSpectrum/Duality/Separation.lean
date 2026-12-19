module

public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite separation and simultaneous linear constraints (Appendix A)

We clear the rational constraint first and eliminate one variable at a time.
A partial state records all disjoint unions already priced. Comparing every
lower and upper bound on the new coordinate is integer Fourier–Motzkin
elimination. Only the *stabilized* order below will have additive cancellation.
-/

noncomputable section
namespace GraphSpectrum.Duality

variable {R : Type*} [CommSemiring R]

structure OrderData (r : R → R → Prop) : Prop where
  refl : ∀ x, r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  add : ∀ {x y u v}, r x y → r u v → r (x + u) (y + v)
  cancel : ∀ {x y u}, r (x + u) (y + u) → r x y
  mul : ∀ {x y}, r x y → ∀ z, r (z * x) (z * y)
  bot : ∀ x, r 0 x
  bound : ∀ x, ∃ n : ℕ, r x n
  proper : ¬ r 1 0
  unit : ∀ x, x ≠ 0 → r 1 x

def states (r : R → R → Prop) : Set (R → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧ ∀ x y, r x y → f x ≤ f y}


variable {r : R → R → Prop}
structure Partial (r : R → R → Prop) (E : R → ℝ → Prop) : Prop where
  zero : E 0 0
  one : E 1 1
  add : ∀ {x y a b}, E x a → E y b → E (x + y) (a + b)
  mono : ∀ {x y a b}, E x a → E y b → r x y → a ≤ b

theorem OrderData.nat (d : OrderData r) {m n : ℕ} (h : r m n) : m ≤ n := by
  by_contra! hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
  apply d.proper
  have h₁ : r ((1 : R) + n) m := by
    rw [hk, Nat.cast_add, Nat.cast_succ, add_comm (1 : R)]
    simpa using d.add (d.refl ((n : R) + 1)) (d.bot (k : R))
  exact d.cancel (u := (n : R)) (by simpa using d.trans h₁ h)

variable {E : R → ℝ → Prop}

theorem Partial.scale (e : Partial r E) {x : R} {a : ℝ} (hx : E x a) (n : ℕ) :
    E (n * x) (n * a) := by
  induction n with
  | zero => simpa using e.zero
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul] using e.add ih hx

private def lowers (r : R → R → Prop) (E : R → ℝ → Prop) (t : R) : Set ℝ :=
  {c | ∃ (x y : R) (a b : ℝ) (n : ℕ), E x a ∧ E y b ∧ 0 < n ∧
    r x (y + n*t) ∧ c = (a - b) / n}

/-- All integral lower/upper pairs have a common copy of the new variable
after cross multiplication. Cancel it, then use the old partial state. -/
private theorem lower_le_upper (d : OrderData r) (e : Partial r E) {t u v : R}
    {c g : ℝ} {m : ℕ} (hu : E u c) (hv : E v g) (hm : 0 < m) (h : r (u + m*t) v) :
    ∀ a ∈ lowers r E t, a ≤ (g - c) / m := by
  rintro _ ⟨x, y, a, b, n, hx, hy, hn, hl, rfl⟩
  have key : r (m*x + n*u) (m*y + n*v) := by
    apply d.cancel (u := (m : R)*n*t)
    convert d.add (d.mul hl m) (d.mul h n) using 1 <;> ring
  have hprice := e.mono (e.add (e.scale hx m) (e.scale hu n))
    (e.add (e.scale hy m) (e.scale hv n)) key
  apply (div_le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))
    (by exact_mod_cast hm : 0 < (m : ℝ))).2
  linarith

private theorem cut (d : OrderData r) (e : Partial r E) (t : R) :
    ∃ c : ℝ, ∀ (x y : R) (a b : ℝ) (n : ℕ), E x a → E y b → 0 < n →
      (r x (y + n*t) → a ≤ b + n*c) ∧ (r (x + n*t) y → a + n*c ≤ b) := by
  have hne : (lowers r E t).Nonempty :=
    ⟨_, 0, 0, 0, 0, 1, e.zero, e.zero, Nat.one_pos, d.bot _, rfl⟩
  obtain ⟨N, hN⟩ := d.bound t
  have hb : BddAbove (lowers r E t) := by
    have eg : E N N := by simpa using e.scale e.one N
    exact ⟨_, lower_le_upper d e e.zero eg Nat.one_pos (by simpa using hN)⟩
  refine ⟨sSup (lowers r E t), ?_⟩
  intro x y a b n hx hy hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro h
    have hp := (div_le_iff₀ hn').1
      (le_csSup hb (show (a-b)/(n:ℝ) ∈ lowers r E t from ⟨x,y,a,b,n,hx,hy,hn,h,rfl⟩))
    linarith
  · intro h
    have hp := (le_div_iff₀ hn').1 (csSup_le hne (lower_le_upper d e hx hy hn h))
    linarith

theorem extend (d : OrderData r) (e : Partial r E) (t : R) :
    ∃ F, Partial r F ∧ (∀ x a, E x a → F x a) ∧ ∃ b, F t b := by
  obtain ⟨c, hc⟩ := cut d e t
  let F : R → ℝ → Prop := fun x a => ∃ (y : R) (b : ℝ) (n : ℕ),
    E y b ∧ x = y + n*t ∧ a = b + n*c
  have hi : ∀ x a, E x a → F x a := fun x a h => ⟨x,a,0,h,by simp,by simp⟩
  refine ⟨F, ⟨hi _ _ e.zero, hi _ _ e.one, ?_, ?_⟩, hi, c, 0, 0, 1, e.zero, by simp, by simp⟩
  · rintro _ _ _ _ ⟨x,a,m,hx,rfl,rfl⟩ ⟨y,b,n,hy,rfl,rfl⟩
    exact ⟨x+y,a+b,m+n,e.add hx hy,by push_cast; ring,by push_cast; ring⟩
  · rintro _ _ _ _ ⟨x,a,m,hx,rfl,rfl⟩ ⟨y,b,n,hy,rfl,rfl⟩ h
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      have hp := (hc x y a b k hx hy (by omega)).1 (d.cancel (u := m*t) (by
        convert h using 1
        push_cast
        ring))
      push_cast
      linarith
    · exact add_le_add_left (e.mono hx hy (d.cancel h)) _
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm.le
      have hp := (hc x y a b k hx hy (by omega)).2 (d.cancel (u := n*t) (by
        convert h using 1
        push_cast
        ring))
      push_cast
      linarith

/-- Any finite family of coordinates admits simultaneous prices on the entire
additive monoid they generate, not merely on the listed comparisons. -/
theorem finite_stage (d : OrderData r) (s : Finset R) :
    ∃ E, Partial r E ∧ ∀ x ∈ s, ∃ a, E x a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun x a => ∃ n : ℕ, x = n ∧ a = n,
      ⟨⟨0,by simp,by simp⟩, ⟨1,by simp,by simp⟩, ?_, ?_⟩, by simp⟩
    · rintro _ _ _ _ ⟨m,rfl,rfl⟩ ⟨n,rfl,rfl⟩
      exact ⟨m+n, by simp, by simp⟩
    · rintro _ _ _ _ ⟨m,rfl,rfl⟩ ⟨n,rfl,rfl⟩ h
      exact_mod_cast d.nat h
  | insert t s _ ih =>
    obtain ⟨E,e,he⟩ := ih
    obtain ⟨F,hf,hi,ht⟩ := extend d e t
    refine ⟨F,hf,?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hs
    · exact ht
    · obtain ⟨a,ha⟩ := he x hs
      exact ⟨a, hi _ _ ha⟩

private def slice (r : R → R → Prop) (s : Finset R) : Set (R → ℝ) :=
  {f | f 1 = 1 ∧ ∀ x ∈ s, ∀ y ∈ s,
    f (x + y) = f x + f y ∧ (r x y → f x ≤ f y)}

private theorem closed_slice (r : R → R → Prop) (s : Finset R) : IsClosed (slice r s) := by
  simp only [slice, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter ?_
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
    isClosed_iInter fun _ => IsClosed.inter ?_ (isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (continuous_apply _) ((show Continuous (fun f : R → ℝ => f x) from continuous_apply x).add (continuous_apply y))
  · exact isClosed_le (continuous_apply _) (continuous_apply _)

theorem state_nat {f : R → ℝ} (hf : f ∈ states r) (n : ℕ) : f n = n := by
  induction n with
  | zero =>
    have h := hf.2.1 0 0
    simp only [zero_add] at h
    simpa using h.symm
  | succ n ih => rw [Nat.cast_succ, hf.2.1, ih, hf.1, Nat.cast_succ]

/-- Simultaneously impose the possibly infinitely many order inequalities
by compactness of the product of the coordinate intervals. -/
theorem separate (d : OrderData r) :
    (states r).Nonempty ∧ IsCompact (states r) := by
  classical
  choose B hB using d.bound
  let box := Set.Icc (0 : R → ℝ) (fun x => (B x : ℝ))
  have hc : IsCompact box := isCompact_Icc
  let S := fun s : Finset R => box ∩ slice r s
  have comp : ∀ s, IsCompact (S s) := fun s => hc.inter_right (closed_slice r s)
  have ne : ∀ s, (S s).Nonempty := by
    intro s
    obtain ⟨E, e, hs⟩ := finite_stage d s
    let f : R → ℝ := fun x => if h : ∃ a, E x a then h.choose else 0
    have eval : ∀ {x a}, E x a → f x = a := by
      intro x a ha
      have hx : ∃ b, E x b := ⟨a, ha⟩
      rw [show f x = hx.choose from dite_eq_left hx]
      exact le_antisymm (e.mono hx.choose_spec ha (d.refl x)) (e.mono ha hx.choose_spec (d.refl x))
    have hbox : ∀ x, 0 ≤ f x ∧ f x ≤ (B x : ℝ) := by
      intro x
      by_cases h : ∃ a, E x a
      · obtain ⟨a, ha⟩ := h
        rw [eval ha]
        exact ⟨e.mono e.zero ha (d.bot _), e.mono ha (by simpa using e.scale e.one (B x)) (hB x)⟩
      · simp [f, h]
    refine ⟨f, ⟨fun x => (hbox x).1, fun x => (hbox x).2⟩, eval e.one, ?_⟩
    intro x hx y hy
    obtain ⟨a,ha⟩ := hs x hx
    obtain ⟨b,hb⟩ := hs y hy
    rw [eval ha, eval hb]
    exact ⟨eval (e.add ha hb), e.mono ha hb⟩
  have down : Antitone S := by
    intro s t h f hf
    exact ⟨hf.1, hf.2.1, fun x hx y hy => hf.2.2 x (h hx) y (h hy)⟩
  have eq : states r = ⋂ s, S s := by
    ext f
    rw [Set.mem_iInter]
    constructor
    · intro hf s
      refine ⟨⟨?_,?_⟩,hf.1,fun x _ y _ => ⟨hf.2.1 x y, hf.2.2 x y⟩⟩
      · intro x
        have hz : f 0 = 0 := by simpa using state_nat hf 0
        change 0 ≤ f x
        exact hz ▸ hf.2.2 0 x (d.bot x)
      · intro x
        exact (hf.2.2 _ _ (hB x)).trans (state_nat hf (B x)).le
    · intro h
      have p := fun x y : R =>
        (h {x,y}).2.2 x (by simp) y (by simp)
      exact ⟨(h ∅).2.1, fun x y => (p x y).1, fun x y => (p x y).2⟩
  rw [eq]
  have directed : Directed (· ⊇ ·) S :=
    fun s t => ⟨s ∪ t, down Finset.subset_union_left, down Finset.subset_union_right⟩
  exact ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S directed ne comp
    (fun s => (comp s).isClosed),
    (comp ∅).of_isClosed_subset (isClosed_iInter fun s => (comp s).isClosed) (Set.iInter_subset S ∅)⟩

end GraphSpectrum.Duality
