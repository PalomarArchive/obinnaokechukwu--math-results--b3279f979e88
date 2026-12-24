module
public import Patience.EqualizerTourMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Euler-game border from local forward and transposed signs
All auxiliary slots, including the distinguished border, enter the
construction. No assumption about the finished game or its equilibrium
is used. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience.TourBorder
variable {ι : Type*} [Fintype ι]

@[expose] public noncomputable def game (q : ℝ) (A : Matrix ι ι ℝ) (w v : ι → Bool) :
    Matrix (Action ι) (Action ι) ℝ :=
  shiftPayoff q (signedBorder q 1 (selector w) (selector v) (core A w v))

/-- The extra singleton on each side is distinct from every lifted padding slot. -/
@[expose] public def unitSlots {α : Type*} (d : Bool) (u : α ↪ ι) : Option α ↪ Action ι where
  toFun
    | none => if d then some (.inr (.inr ())) else some (.inl ())
    | some i => some (.inr (.inl (u i)))
  inj' := by
    rintro (_|i) (_|j) h
    · rfl
    · cases d <;> cases h
    · cases d <;> cases h
    · exact congrArg some (u.injective (by simpa using h))

/-- Every unit slot gives a separate probability equal to the reciprocal
denominator. In particular p padded coordinates give p+1 such actions. -/
public theorem unitSlots_probability {α : Type*} (q : ℝ) (w : ι → Bool) (f : ι → ℝ) (d : Bool)
    (u : α ↪ ι) (hf : ∀ i, |f (u i)|=1) (i : Option α) :
    normalizeMass (sideMass q w f d) (unitSlots d u i) = (4-1/q+2*absMass f)⁻¹ := by
  have h1 : sideMass q w f d (unitSlots d u i) = 1 := by
    cases i with
    | none => cases d <;> rfl
    | some i => exact hf i
  change (∑ j,sideMass q w f d j)⁻¹ * _ = _
  rw [sideMass_sum,h1,mul_one]

/-- The sharp signed minimum follows from any nonzero integral coordinate
with prescribed sign. -/
public theorem one_le_sign_mul_of_int (s : Bool) (z : ℤ)
    (h : 0 < (2*bitEntry s-1)*(z : ℝ)) : 1 ≤ (2*bitEntry s-1)*(z : ℝ) := by
  cases s <;> norm_num [bitEntry] at h ⊢
  · have hz : z < 0 := h
    exact_mod_cast (show (1 : ℤ) ≤ -z by omega)
  · have hz : 0 < z := by exact_mod_cast h
    exact_mod_cast (show 1 ≤ z by omega)

private theorem quarter_probability (q : ℝ) (hq : 1 ≤ q) (w : ι → Bool) (f : ι → ℝ)
    (h : ∀ i, 1 ≤ signVec w i*f i) (d : Bool) :
    ∃ i, 1/4 ≤ normalizeMass (sideMass q w f d) i := by
  obtain ⟨i,hi⟩ := sideMass_quarter q hq w f d
  have hp := (sideMass_min q hq w f h d).1
  have hs : 0 < ∑ j, sideMass q w f d j :=
    Finset.sum_pos (fun j _ => zero_lt_one.trans_le (hp j)) Finset.univ_nonempty
  refine ⟨i,?_⟩
  change 1/4 ≤ (∑ j,sideMass q w f d j)⁻¹ * sideMass q w f d i
  rw [inv_mul_eq_div,le_div_iff₀ hs]; linarith

/-- Game-level conclusion of §3.2 given only the two local, unbordered
linear solves and the coordinatewise signed margins. Both optima are
uniquely specified and the game is in the stated alphabet. -/
public theorem local_game [DecidableEq ι] (q : ℕ) (hq : 0 < q) (A : Matrix ι ι ℝ)
    (hA : IsUnit A) (hg : IsPayoffGrid q A) (w v : ι → Bool) (f l : ι → ℝ)
    (hfor : A *ᵥ f = signVec v) (hback : Aᵀ *ᵥ l = signVec w)
    (hf : ∀ i, 1 ≤ signVec w i*f i) (hl : ∀ i, 1 ≤ signVec v i*l i) :
    let X := sideMass q v l false
    let Y := sideMass q w f true
    let Λ := 4-1/(q : ℝ)+2*absMass f
    IsPayoffGrid q (game q A w v) ∧ Λ=4-1/(q : ℝ)+2*absMass l ∧
    (∀ x y t, SaddleAt (game q A w v) x y t ↔
      x=normalizeMass X ∧ y=normalizeMass Y ∧ 2*t-q=Λ⁻¹) ∧
    ((∀ i, Λ⁻¹ ≤ normalizeMass X i) ∧ (∃ i, normalizeMass X i = Λ⁻¹)) ∧
    ((∀ i, Λ⁻¹ ≤ normalizeMass Y i) ∧ (∃ i, normalizeMass Y i = Λ⁻¹)) ∧
    (∃ i, 1/4 ≤ normalizeMass X i) ∧ (∃ i, 1/4 ≤ normalizeMass Y i) := by
  intro X Y Λ
  have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hu := core_isUnit A w v hA
  have hC := core_grid q hq A w v hg
  have hFt : (core A w v)⁻¹ *ᵥ (fun i => bitEntry (selector v i)) = front w f := by
    rw [← core_front A w v f hfor,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),
      one_mulVec]
  have hBt : ((core A w v)ᵀ)⁻¹ *ᵥ (fun i => bitEntry (selector w i)) = back v l := by
    rw [← core_back A w v l hback,mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ((isUnit_transpose _).mpr hu)),one_mulVec]
  have H := border_equilibrium q hq 1 (by simp) (selector w) (selector v) (core A w v) hu hC
  dsimp only at H
  rw [hFt,hBt,front_mass _ w f hf,back_mass _ v l hl] at H
  have hx := sideMass_min q hqr v l hl false
  have hy := sideMass_min q hqr w f hf true
  obtain ⟨g,he,hs,hm,hn⟩ := H hx.1 hx.2 hy.1 hy.2
  rw [he,sideMass_sum] at hs hm hn
  rw [sideMass_sum,sideMass_sum] at he
  exact ⟨g,he.symm,hs,hm,hn,quarter_probability q hqr v l hl false,
    quarter_probability q hqr w f hf true⟩

/-- A single amplified forward coordinate lower-bounds the full denominator. -/
public theorem coordinate_le_denominator (q : ℝ) (hq : 1 ≤ q) (f : ι → ℝ) (i : ι) :
    |f i| ≤ 4-1/q+2*absMass f := by
  have ht : |f i| ≤ absMass f := Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
  have hr : 1/q ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hq)).mpr (by simpa)
  linarith [abs_nonneg (f i)]

end Patience.TourBorder
