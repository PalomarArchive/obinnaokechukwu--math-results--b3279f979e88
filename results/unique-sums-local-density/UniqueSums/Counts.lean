module

public import UniqueSums.Explicit
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Counts in prefixes and half-open relative intervals -/

open scoped Classical in
noncomputable section
namespace UniqueSums

/-- All n∈A at most a real endpoint; the extra real inequality handles negative endpoints. -/
noncomputable def prefFin (A : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊+1)).filter fun n => n ∈ A ∧ (n:ℝ) ≤ x

@[simp] theorem mem_prefix {A : Set ℕ} {x : ℝ} {n : ℕ} :
    n ∈ prefFin A x ↔ n ∈ A ∧ (n:ℝ) ≤ x := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2)),h⟩

noncomputable def prefCount (A : Set ℕ) (x : ℝ) : ℝ := (prefFin A x).card

/-- Relative increments in terms of prefFin counting functions, exactly as in Theorem 1. -/
def LowerLocal (A : Set ℕ) (c : ℝ) : Prop :=
  ∃ η > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X, η*Real.sqrt x ≤ prefCount A ((1+c)*x)-prefCount A x

def SqrtOrder (A : Set ℕ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ X : ℝ, ∀ x ≥ X,
    c*Real.sqrt x ≤ prefCount A x ∧ prefCount A x ≤ C*Real.sqrt x

def doubleSet (A : Set ℕ) : Set ℕ := (2*·) '' A

theorem double_count (A : Set ℕ) (x : ℝ) : prefCount (doubleSet A) x = prefCount A (x/2) := by
  have h : prefFin (doubleSet A) x = (prefFin A (x/2)).image (2*·) := by
    ext n
    simp only [mem_prefix,Finset.mem_image,doubleSet,Set.mem_image]
    constructor
    · rintro ⟨⟨k,hk,rfl⟩,hle⟩
      refine ⟨k,⟨hk,?_⟩,rfl⟩; push_cast at hle; linarith
    · rintro ⟨k,⟨hk,hle⟩,rfl⟩
      refine ⟨⟨k,hk,rfl⟩,?_⟩; push_cast; linarith
  unfold prefCount
  rw [h,Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega)]

theorem lower_count_of_embedding {A : Set ℕ} {x y : ℝ} (hxy : x ≤ y) {T : Finset ℕ}
    (f : ℕ → ℕ) (hf : Function.Injective f)
    (hmap : ∀ i ∈ T, f i ∈ A ∧ x < (f i:ℝ) ∧ (f i:ℝ) ≤ y) :
    (T.card:ℝ) ≤ prefCount A y - prefCount A x := by
  have hsub : prefFin A x ⊆ prefFin A y := by
    intro n hn; obtain ⟨ha,hle⟩ := mem_prefix.mp hn
    exact mem_prefix.mpr ⟨ha,hle.trans hxy⟩
  have hc : T.card ≤ (prefFin A y \ prefFin A x).card := by
    apply Finset.card_le_card_of_injOn f _ hf.injOn
    intro n hn
    obtain ⟨ha,hl,hu⟩ := hmap n hn
    exact Finset.mem_sdiff.mpr ⟨mem_prefix.mpr ⟨ha,hu⟩,fun h => hl.not_ge (mem_prefix.mp h).2⟩
  have hh := Finset.card_sdiff_add_card_eq_card hsub
  unfold prefCount
  apply (le_sub_iff_add_le).2
  exact_mod_cast (show T.card + (prefFin A x).card ≤ (prefFin A y).card by omega)

/-- A and 2A produce only distinct integer sums, each in [0,2x]. -/
theorem explicit_product_upper {x : ℝ} (hx : 0 ≤ x) :
    prefCount explicitA x * prefCount (doubleSet explicitA) x ≤ 2*x+1 := by
  let A := prefFin explicitA x
  let B := prefFin (doubleSet explicitA) x
  have h : (A ×ˢ B).card ≤ (Finset.range (⌊2*x⌋₊+1)).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.1 + z.2)
    · rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
      have la := (mem_prefix.mp ha).2
      have lb := (mem_prefix.mp hb).2
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      exact Nat.le_floor (by push_cast; linarith)
    · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hab'
      obtain ⟨u,hu,rfl⟩ := (mem_prefix.mp hb).1
      obtain ⟨v,hv,rfl⟩ := (mem_prefix.mp hb').1
      have he' : ((⟨a,(mem_prefix.mp ha).1⟩,⟨u,hu⟩) : explicitA × explicitA) =
          (⟨a',(mem_prefix.mp ha').1⟩,⟨v,hv⟩) := explicit_double_injective he
      have h1 := congrArg Prod.fst he'; have h2 := congrArg Prod.snd he'
      have haeq := congrArg Subtype.val h1
      have hueq := congrArg Subtype.val h2
      change a = a' at haeq; change u = v at hueq
      simp [haeq,hueq]
  rw [Finset.card_product,Finset.card_range] at h
  have hr : (A.card:ℝ)*B.card ≤ ⌊2*x⌋₊+1 := by exact_mod_cast h
  exact hr.trans (by linarith [Nat.floor_le (show 0 ≤ 2*x by positivity)])

end UniqueSums
end
