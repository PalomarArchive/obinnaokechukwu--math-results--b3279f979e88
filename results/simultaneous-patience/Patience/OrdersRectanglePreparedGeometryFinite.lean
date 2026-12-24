module
public import Patience.OrdersRectanglePreparedSimpleBranch

/-! # Finite support of the shared rectangle head

The single front/branch/cap/prepared/geometry controller has an exact
finite phase space, finite typed bank alphabets, and bounded instructions
on a genuine Mathlib TM2. The compiler clock applies directly to each
certified active run, from literal six-word startup owners. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedGeometryTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open CountedTapeShuttle (TapeCfg)
open CountedStackCompiler (Bounded)
open ConditionalTM2 (Ticks)

instance prepBankFinite : Finite RectangleRawPreparedTM2.Bank := by
  let f : RectangleRawPreparedTM2.Bank → RectangleRawPreparedTM2.Raw ⊕ RectangleRawPreparedTM2.Prep
    | .raw b => .inl b
    | .prep b => .inr b
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

instance prepPhaseFinite : Finite RectangleRawPreparedTM2.Phase := by
  let f : RectangleRawPreparedTM2.Phase → RectangleRawCapTM2.Phase ⊕ (Bool × ChosenPreparedStreamTM2.Phase) ⊕ Bool ⊕ Unit
    | .raw q => .inl q
    | .prepare b q => .inr (.inl (b,q))
    | .done b => .inr (.inr (.inl b))
    | .bad => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

instance phaseFinite : Finite Phase := by
  let f : Phase → RectangleRawPreparedTM2.Phase ⊕ (Lane × SpanWordTransformTM2.Phase) ⊕
      RecipeRawNumberedGeometryTM2.Phase ⊕ Unit
    | .raw p => .inl p
    | .copy k p => .inr (.inl (k,p))
    | .geo p => .inr (.inr (.inl p))
    | .invalid => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _
noncomputable instance rawBanks : Fintype Raw := Fintype.ofFinite _
noncomputable instance banks : Fintype Bank := inferInstanceAs (Fintype (Raw ⊕ (Geo ⊕ Scratch)))
noncomputable instance bankSymbols (k : Bank) : Fintype (Alphabet k) := by
  rcases k with (k|k)
  · cases k with
    | raw t => exact RectangleRawCapTM2.alphFinite t
    | prep t => exact ChosenPreparedOneTape.symbols t
  · exact inferInstanceAs (Fintype Bool)

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ h | peek _ _ _ h | pop _ _ _ h | load _ _ h => exact h
  | branch _ _ _ h h' => exact ⟨h,h'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S :=
  ⟨_,tr_supports (machine A) ⟨Finset.mem_univ _,fun q _ => stmt_support (machine A q)⟩⟩

theorem initial_bound (w m n rank q i j : ℕ) (v : Register) :
    Bounded (input w m n rank q i j v).stk w := by
  intro b
  rcases b with (k|(k|k))
  · cases k with
    | raw k =>
      cases k with
      | raw k => exact RectangleRawSimpleTM2.rawInput_bound w m n rank q i j v k
      | cap _ => exact Nat.zero_le _
    | prep _ => exact Nat.zero_le _
  · cases k with
    | raw k => cases k <;> exact Nat.zero_le _
    | numbered _ => exact Nat.zero_le _
  · exact Nat.zero_le _

def clock (A w t : ℕ) : ℕ :=
  let B := max (A+1) 14
  t*(1+B*(2*(w+t*B)+3))

theorem clock_mono (A w : ℕ) {t₁ t₂ : ℕ} (h : t₁≤t₂) : clock A w t₁≤clock A w t₂ := by
  unfold clock
  exact Nat.mul_le_mul h (by gcongr)

theorem exact_tape_trace {A w m n rank q i j k : ℕ} {v : Register} {s : Cfg}
    (run : Ticks (TM2.step (machine A)) k (input w m n rank q i j v) s)
    (x : TapeCfg Alphabet Phase Register) (hx : TrCfg (input w m n rank q i j v) x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ t≤clock A w k, TrCfg s y ∧
      Ticks (TM1.step (tr (machine A))) t x y :=
  CountedStackCompiler.translate_run (machine A) run hx w (max (A+1) 14)
    (initial_bound w m n rank q i j v) (stack_calls A)

theorem encoded_simple_tape {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) (v : Register)
    (x : TapeCfg Alphabet Phase Register) (hx : TrCfg (input w m n rank q i j v) x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ t≤clock A w (116*w+368), ∃ z b s,
      TrCfg ⟨some (simple b),z,s⟩ y ∧ Ticks (TM1.step (tr (machine A))) t x y ∧
      simpleWord b s=bits w (rectPayoff A m n rank q i j) := by
  obtain ⟨k,hk,z,b,s,E,EO⟩ := encoded_simple (A := A) hm hn hk hi hj hs v
  obtain ⟨y,t,ht,hy,hT⟩ := exact_tape_trace E x hx
  exact ⟨y,t,ht.trans (clock_mono A w hk),z,b,s,hy,hT,EO⟩

end Patience.Orders.Query.RectanglePreparedGeometryTM2
