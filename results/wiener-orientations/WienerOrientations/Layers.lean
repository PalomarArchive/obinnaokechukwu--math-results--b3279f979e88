module

public import WienerOrientations.Excess
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The independent suffix blocks and complete join of Lemma 2.1. -/
namespace WienerOrientations
namespace Layers

open Finset
noncomputable section
variable {V : Type*} {p N : ℕ} {dropFirst : Bool}

abbrev Block (p : ℕ) (dropFirst : Bool) := {i : Fin p // dropFirst = false ∨ 0 < i.val}
abbrev Source (p N : ℕ) (dropFirst : Bool) := Block p dropFirst × Fin N
abbrev Vertex (V : Type*) (p N : ℕ) (dropFirst : Bool) := V ⊕ (Source p N dropFirst ⊕ Fin N)

def base (x : V) : Vertex V p N dropFirst := .inl x
def src (x : Source p N dropFirst) : Vertex V p N dropFirst := .inr (.inl x)
def sink (x : Fin N) : Vertex V p N dropFirst := .inr (.inr x)

def related (B : SimpleGraph V) (rank : V → Fin p) :
    Vertex V p N dropFirst → Vertex V p N dropFirst → Prop
  | .inl x, .inl y => B.Adj x y
  | .inr (.inl s), .inl x => s.1.val ≤ rank x
  | .inl x, .inr (.inl s) => s.1.val ≤ rank x
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

def host (B : SimpleGraph V) (rank : V → Fin p) (N : ℕ) (dropFirst : Bool) :
    SimpleGraph (Vertex V p N dropFirst) where
  Adj := related B rank
  symm := by
    constructor
    rintro (x | s | t) (y | r | u) h <;> simp only [related] at h ⊢ <;>
      first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (x | s | t) h
    · exact (B.loopless.irrefl _) h
    · exact h
    · exact h

def forward (rank : V → Fin p) (D : Digraph V) : Prop :=
  ∀ ⦃x y⦄, D.Adj x y → rank x ≤ rank y

def extend (rank : V → Fin p) (N : ℕ) (dropFirst : Bool) (D : Digraph V) :
    Digraph (Vertex V p N dropFirst) where
  Adj
    | .inl x, .inl y => D.Adj x y
    | .inr (.inl s), .inl x => s.1.val ≤ rank x
    | .inr (.inl _), .inr (.inr _) => True
    | _, _ => False

variable [Fintype V] {B : SimpleGraph V} {D : Digraph V} {rank : V → Fin p}

omit [Fintype V] in
private theorem extension_orients (hD : Orients B D) :
    Orients (host B rank N dropFirst) (extend rank N dropFirst D) := by
  constructor
  · rintro (x|s|t) (y|r|u) <;> simp [host,related,extend,hD.support]
  · rintro (x|s|t) (y|r|u) a b <;>
      simp only [extend] at a b
    exact hD.asymmetric a b

omit [Fintype V] in
private theorem old_walk (x : V) (y : Vertex V p N dropFirst) (n : ℕ) :
    reachesIn (extend rank N dropFirst D) (base x) y n ↔
      ∃ v, y = base v ∧ reachesIn D x v n := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨x, Eq.symm h, rfl⟩
    · rintro ⟨v, rfl, h⟩
      exact congrArg base (show x = v from h)
  | succ n ih =>
    constructor
    · rintro ⟨z|s|t, a, r⟩
      · obtain ⟨v, h, hv⟩ := (ih z).mp r
        exact ⟨v, h, z, a, hv⟩
      · exact False.elim a
      · exact False.elim a
    · rintro ⟨v, e, z, a, r⟩
      exact ⟨base z, a, (ih z).mpr ⟨v, e, r⟩⟩

omit [Fintype V] in
private theorem shortcut (hf : forward rank D) (s : Source p N dropFirst)
    (x y : Vertex V p N dropFirst) (n : ℕ)
    (a : (extend rank N dropFirst D).Adj (src s) x)
    (r : reachesIn (extend rank N dropFirst D) x y n) :
    (extend rank N dropFirst D).Adj (src s) y := by
  induction n generalizing x with
  | zero =>
    change x = y at r
    exact r ▸ a
  | succ n ih =>
    obtain ⟨z, b, hz⟩ := r
    apply ih z _ hz
    rcases x with x|r|t
    · rcases z with z|r|t
      · exact le_trans (show s.1.val ≤ rank x from a) (hf (show D.Adj x z from b))
      · exact False.elim b
      · exact False.elim b
    · exact False.elim a
    · exact False.elim b

omit [Fintype V] in
private theorem no_charge {W : Type*} {A : Digraph W} {x y : W}
    (h : ∀ n, reachesIn A x y (n+1) → A.Adj x y) :
    (if 2 ≤ distance A x y then distance A x y else 0) = 0 := by
  apply ite_eq_right
  intro hb
  have pos : 0 < distance A x y := by omega
  have hw : reachesIn A x y (distance A x y) :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf pos)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hn] at hw
  have r : reachesIn A x y 1 := ⟨y, h n hw, rfl⟩
  have : distance A x y ≤ 1 := Nat.sInf_le (s := {k | reachesIn A x y k}) r
  omega

theorem extension_preserves (hD : Orients B D) (hf : forward rank D) (N : ℕ) (dropFirst : Bool) :
    Orients (host B rank N dropFirst) (extend rank N dropFirst D) ∧
    excess (extend rank N dropFirst D) = excess D ∧
    ∀ x y, distance (extend rank N dropFirst D) (base x) (base y) = distance D x y := by
  let E := extend rank N dropFirst D
  have hold (x y : V) : distance E (base x) (base y) = distance D x y := by
    unfold distance
    congr 1
    ext n
    change reachesIn E (base x) (base y) n ↔ _
    rw [old_walk]
    simp [base]
  refine ⟨extension_orients hD, ?_, hold⟩
  let charge := fun x y => if 2 ≤ distance E x y then distance E x y else 0
  have hb (x : V) (z : Source p N dropFirst ⊕ Fin N) : charge (.inl x) (.inr z) = 0 := by
    apply no_charge
    intro n r
    obtain ⟨_, eq, _⟩ := (old_walk x _ _).mp r
    exact False.elim (Sum.inr_ne_inl eq)
  have hn (z : Source p N dropFirst ⊕ Fin N) (y : Vertex V p N dropFirst) :
      charge (.inr z) y = 0 := by
    apply no_charge
    rintro n ⟨x,a,r⟩
    rcases z with s|t
    · exact shortcut hf s x y n a r
    · exact False.elim a
  change (∑ x, ∑ y, charge x y) = excess D
  rw [Fintype.sum_sum_type, sum_eq_zero (fun z _ => sum_eq_zero (fun y _ => hn z y)), add_zero]
  unfold excess
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_sum_type, sum_eq_zero (fun z _ => hb x z), add_zero]
  apply sum_congr rfl
  intro y _
  change (if 2 ≤ distance E (base x) (base y) then distance E (base x) (base y) else 0) = _
  rw [hold]

private theorem pure_center {W I : Type*} [Fintype W] [Fintype I]
    {G : SimpleGraph W} {A : Digraph W} (hA : Orients G A) (cheap : excess A < 2*(N-1))
    (z : W) (f : I → W) (hinj : Function.Injective f) (hsize : N ≤ Fintype.card I)
    (ha : ∀ i, G.Adj (f i) z) (hn : ∀ i j, ¬G.Adj (f i) (f j))
    (i j : I) (h : A.Adj (f i) z) (k : A.Adj z (f j)) : False := by
  classical
  let r : I → W × W := fun b =>
    if A.Adj (f b) z then (f b, f j) else (f i, f b)
  let u := (univ : Finset I).erase i
  have inj : Set.InjOn r u := by
    intro b hb c hc he
    have hb' := (mem_erase.mp hb).1
    have hc' := (mem_erase.mp hc).1
    unfold r at he
    split_ifs at he with h₁ h₂ h₃
    · exact hinj (congrArg Prod.fst he)
    · exact False.elim (hb' (hinj (congrArg Prod.fst he)))
    · exact False.elim (hc' (hinj (congrArg Prod.fst he.symm)))
    · exact hinj (congrArg Prod.snd he)
  have count := charge_two_steps hA (u.image r) (by
    intro p hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    unfold r
    split
    next hb => exact ⟨hn b j, z, hb, k⟩
    next hb => exact ⟨hn i b, z, h, ((hA.support _ _).mp (ha b)).resolve_left hb⟩)
  rw [card_image_of_injOn inj, show u.card = Fintype.card I - 1 from card_erase_of_mem (mem_univ i)] at count
  omega

private theorem charged_fiber {W : Type*} [Fintype W] {G : SimpleGraph W} {A : Digraph W}
    (hA : Orients G A) (cheap : excess A < 2*(N-1)) (f : Fin N → W × W)
    (hinj : Function.Injective f)
    (h : ∀ i, ¬G.Adj (f i).1 (f i).2 ∧ ∃ z, A.Adj (f i).1 z ∧ A.Adj z (f i).2) :
    False := by
  classical
  have count := charge_two_steps hA (univ.image f) (by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact h i)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at count
  omega

private theorem normalized {A : Digraph (Vertex V p N dropFirst)}
    (hA : Orients (host B rank N dropFirst) A)
    (cheap : excess A < 2*(N-1)) {s₀ : Source p N dropFirst} {t₀ : Fin N}
    (a : A.Adj (src s₀) (sink t₀)) :
    ∃ D : Digraph V, Orients B D ∧ forward rank D ∧ A = extend rank N dropFirst D := by
  have hs : Function.Injective (src : Source p N dropFirst → Vertex V p N dropFirst) :=
    fun _ _ he => Sum.inl.inj (Sum.inr.inj he)
  have ht : Function.Injective (sink : Fin N → Vertex V p N dropFirst) :=
    fun _ _ he => Sum.inr.inj (Sum.inr.inj he)
  have hcard : N ≤ Fintype.card (Source p N dropFirst) := by
    have h := Fintype.card_le_of_injective
      (fun i : Fin N => (s₀.1, i)) (fun _ _ e => congrArg Prod.snd e)
    rwa [Fintype.card_fin] at h
  have column (s : Source p N dropFirst) : A.Adj (src s) (sink t₀) := by
    refine ((hA.support (src s) (sink t₀)).mp trivial).resolve_right (fun b => ?_)
    exact pure_center hA cheap (sink t₀) src hs hcard (fun _ => trivial)
      (fun _ _ c => c) s₀ s a b
  have join (s : Source p N dropFirst) (t : Fin N) : A.Adj (src s) (sink t) := by
    refine ((hA.support (src s) (sink t)).mp trivial).resolve_right (fun b => ?_)
    exact pure_center hA cheap (src s) sink ht (by simp) (fun _ => trivial)
      (fun _ _ c => c) t t₀ b (column s)
  have outward (s : Source p N dropFirst) (x : V) (h : s.1.val ≤ rank x) :
      A.Adj (src s) (base x) := by
    refine ((hA.support (src s) (base x)).mp h).resolve_right (fun b => ?_)
    exact charged_fiber hA cheap (fun t => (base x, sink t))
      (fun _ _ he => ht (congrArg Prod.snd he))
      (fun t => ⟨(fun c => c), src s, b, join s t⟩)
  let D : Digraph V := ⟨fun x y => A.Adj (base x) (base y)⟩
  have hD : Orients B D :=
    ⟨fun x y => hA.support (base x) (base y), fun a b => hA.asymmetric a b⟩
  refine ⟨D, hD, ?_, ?_⟩
  · intro x y h
    by_contra! back
    have pos : 0 < (rank x).val := Nat.lt_of_le_of_lt (Nat.zero_le _) back
    let b : Block p dropFirst := ⟨rank x, .inr pos⟩
    exact charged_fiber hA cheap (fun i => (src (b, i), base y))
      (fun _ _ he => congrArg Prod.snd (hs (congrArg Prod.fst he)))
      (fun i => ⟨(fun c => not_le.mpr back c), base x, outward (b,i) x le_rfl, h⟩)
  · have sub : ∀ x y, (extend rank N dropFirst D).Adj x y → A.Adj x y := by
      rintro (x|s|t) (y|r|u) h
      · exact h
      · exact False.elim h
      · exact False.elim h
      · exact outward s y h
      · exact False.elim h
      · exact join s u
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
    apply Digraph.ext
    funext x y
    apply propext
    refine ⟨fun h => ?_, sub x y⟩
    have edge := (hA.support x y).mpr (.inl h)
    exact ((extension_orients hD).support x y).mp edge |>.resolve_right
      (fun b => hA.asymmetric h (sub y x b))

theorem cheap_forces (hp : 1 ≤ p) (ho : dropFirst = true → 2 ≤ p) (hN : 2 ≤ N)
    (A : Digraph (Vertex V p N dropFirst)) (hA : Orients (host B rank N dropFirst) A)
    (cheap : excess A < 2 * (N-1)) :
    ∃ D : Digraph V, Orients B D ∧ forward rank D ∧
      (A = extend rank N dropFirst D ∨ A = reverse (extend rank N dropFirst D)) := by
  obtain ⟨b⟩ : Nonempty (Block p dropFirst) := by
    by_cases h : dropFirst = true
    · have := ho h
      exact ⟨⟨⟨1, by omega⟩, .inr (Nat.zero_lt_succ 0)⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, .inl (by simpa using h)⟩⟩
  let t : Fin N := ⟨0, by omega⟩
  let s : Source p N dropFirst := (b,t)
  rcases (hA.support (src s) (sink t)).mp trivial with a|a
  · obtain ⟨D, hD, hf, h⟩ := normalized hA cheap a
    exact ⟨D, hD, hf, .inl h⟩
  · have hr : excess (reverse A) < 2*(N-1) := by rwa [excess_reverse]
    obtain ⟨D, hD, hf, h⟩ := normalized (s₀ := s) (t₀ := t) hA.reverse_dir hr a
    exact ⟨D, hD, hf, .inr (congrArg reverse h)⟩

end
end Layers
end WienerOrientations
