module

public import AdderBounds.FourTable
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-! # The 101-copy four-sender inputs (§8.2)
Masks of a given cardinality are chosen first, followed by the count index
and an unrestricted word of label variants. No sender sees another's choice.
-/
open Finset
namespace AdderBounds.Four
abbrev E := Fin 101
abbrev Bits := E → Bit
abbrev Label (m : ℕ → ℕ) :=
  (Σ i : Fin 102, ↥(powersetCard i.val (univ : Finset E)) × Fin (m i.val)) × Bits

def widths (i : ℕ) := i/44 + 1
def band (a b i : ℕ) := if a ≤ i ∧ i ≤ b then 1 else 0
abbrev LA := Label widths
abbrev LB := Label (band 42 59)
abbrev LC := Label (band 44 57)
abbrev All := LA × LB × LC × Bits

def mask {m : ℕ → ℕ} (x : Label m) : Finset E := x.1.2.1.val
def number {m : ℕ → ℕ} (x : Label m) : ℕ := x.1.2.2.val
def first (S : Finset E) (k : ℕ) := ((S.sort (· ≤ ·)).take (44*k)).toFinset

def aSymbol (x : LA) (e : E) : ASym :=
  (if e ∈ first (mask x) (number x) then 2 else if e ∈ mask x then 1 else 0, x.2 e)

def marked {m : ℕ → ℕ} (x : Label m) (e : E) : BSym :=
  (if e ∈ mask x then 1 else 0, x.2 e)

def letters (x : All) (e : E) : X :=
  (aSymbol x.1 e, marked x.2.1 e, marked x.2.2.1 e, x.2.2.2 e)

def weight (m : ℕ → ℕ) := ∑ i ∈ range 102, Nat.choose 101 i * m i

theorem card_label (m : ℕ → ℕ) : Fintype.card (Label m) = weight m * 2^101 := by
  simp only [Label, Bits, Bit, E, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_fun]
  rw [Fin.sum_univ_eq_sum_range (fun i => Nat.choose 101 i * m i)]
  rfl

lemma mask_card {m : ℕ → ℕ} (x : Label m) : (mask x).card = x.1.1.val :=
  (mem_powersetCard.mp x.1.2.1.property).2

lemma label_ext {m : ℕ → ℕ} {x y : Label m} (hm : mask x = mask y)
    (hk : number x = number y) (hb : x.2 = y.2) : x = y := by
  have hi : x.1.1 = y.1.1 := Fin.ext (by rw [← mask_card x, hm, mask_card y])
  rcases x with ⟨⟨i, s, k⟩, b⟩
  rcases y with ⟨⟨j, t, l⟩, c⟩
  change i = j at hi
  subst j
  have hs : s = t := Subtype.ext hm
  have hkl : k = l := Fin.ext hk
  change b = c at hb
  rw [hs, hkl, hb]

lemma first_sub (S : Finset E) (k : ℕ) : first S k ⊆ S := by
  intro e h
  exact (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))

lemma first_card (x : LA) : (first (mask x) (number x)).card = 44 * number x := by
  have h : number x < (mask x).card / 44 + 1 := by
    rw [mask_card]
    exact x.1.2.2.isLt
  unfold first
  rw [List.toFinset_card_of_nodup (List.Nodup.sublist (List.take_sublist _ _) (sort_nodup _ _)),
    List.length_take, length_sort, min_eq_left (by omega)]

lemma activity_iff (x : All) (e : E) : active (letters x e) = true ↔ e ∈ mask x.1 := by
  by_cases h : e ∈ first (mask x.1) (number x.1)
  · simp [active, letters, aSymbol, h, first_sub _ _ h]
  · by_cases he : e ∈ mask x.1 <;> simp [active, letters, aSymbol, h, he]

lemma flag_eq (x : All) (e : E) :
    flag (letters x e) = if e ∈ first (mask x.1) (number x.1) then 1 else 0 := by
  by_cases h : e ∈ first (mask x.1) (number x.1) <;>
    by_cases he : e ∈ mask x.1 <;> simp [flag, letters, aSymbol, h, he]

theorem flags_sum (x : All) : ∑ e, flag (letters x e) = 44 * (number x.1 : ℤ) := by
  simp_rw [flag_eq]
  rw [sum_boole, filter_mem_eq_inter, univ_inter, first_card]
  norm_num

private lemma in_band {a b : ℕ} (x : Label (band a b)) :
    a ≤ (mask x).card ∧ (mask x).card ≤ b ∧ number x = 0 := by
  have hx : number x < band a b x.1.1.val := x.1.2.2.isLt
  rw [mask_card]
  unfold band at hx
  split at hx
  · rename_i h
    exact ⟨h.1, h.2, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)⟩
  · exact (Nat.not_lt_zero _ hx).elim

private lemma mark_sum {m : ℕ → ℕ} (x : Label m) :
    (∑ e, ((marked x e).1.val : ℤ)) = ((mask x).card : ℤ) := by
  have h (e : E) : ((marked x e).1.val : ℤ) = if e ∈ mask x then 1 else 0 := by
    by_cases he : e ∈ mask x <;> simp [marked, he]
  simp_rw [h]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem scores_bounds (x : All) :
    130 ≤ ∑ e, score (letters x e) ∧ (∑ e, score (letters x e)) ≤ 173 := by
  have hb := in_band x.2.1
  have hc := in_band x.2.2.1
  simp only [score, letters, sum_add_distrib, ← mul_sum, mark_sum]
  omega


private lemma marked_unique {a b : ℕ} {x y : Label (band a b)} (h : ∀ e, marked x e = marked y e) :
    x = y := by
  apply label_ext
  · ext e
    have ht : ∀ z : Label (band a b), (marked z e).1 = 1 ↔ e ∈ mask z := by
      intro z
      by_cases he : e ∈ mask z <;> simp [marked, he]
    rw [← ht x, ← ht y, h e]
  · rw [(in_band x).2.2, (in_band y).2.2]
  · exact funext fun e => congrArg Prod.snd (h e)

lemma letters_unique : Function.Injective letters := by
  intro x y h
  have ha : x.1 = y.1 := by
    apply label_ext
    · ext e
      rw [← activity_iff x e, ← activity_iff y e, h]
    · have eq := flags_sum x
      rw [h, flags_sum] at eq
      omega
    · exact funext fun e => congrArg (fun z : X => z.1.2) (congrFun h e)
  have hb : x.2.1 = y.2.1 :=
    marked_unique fun e => congrArg (fun z : X => z.2.1) (congrFun h e)
  have hc : x.2.2.1 = y.2.2.1 :=
    marked_unique fun e => congrArg (fun z : X => z.2.2.1) (congrFun h e)
  have hd : x.2.2.2 = y.2.2.2 :=
    funext fun e => congrArg (fun z : X => z.2.2.2) (congrFun h e)
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

private def countIndex (x : E → X) := (∑ e, flag (x e)) / 44
private def recovered (a : E → Bool) (k : ℤ) (e : E) : ℤ :=
  if e ∈ first (univ.filter (fun r => a r = true)) k.toNat then 1 else 0

private lemma correct_k (x : All) : countIndex (letters x) = (number x.1 : ℤ) := by
  unfold countIndex
  rw [flags_sum]
  omega

private lemma flags_by_mask (x : All) :
    short.flags (letters x) () =
    recovered (short.activity ∘ letters x) (countIndex (letters x)) := by
  have h : (univ.filter (fun r => (short.activity ∘ letters x) r = true)) = mask x.1 := by
    ext e
    rw [mem_filter, and_iff_right (mem_univ e)]
    exact activity_iff x e
  funext e
  rw [correct_k, recovered, h, Int.toNat_natCast]
  exact flag_eq x e

/-- The complete 101-fold independent label product decodes uniquely. -/
theorem joint_unique : Function.Injective (fun x : All => short.repeated (letters x)) := by
  have h : Set.InjOn short.repeated (Set.range letters) := by
    refine short.interval_44 (Set.range letters) countIndex recovered ?_ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [correct_k]
      exact flags_sum x
    · rintro _ ⟨x, rfl⟩
      exact flags_by_mask x
    · rintro _ ⟨x, rfl⟩
      exact scores_bounds x
  intro x y e
  exact letters_unique (h (Set.mem_range_self _) (Set.mem_range_self _) e)

end AdderBounds.Four
