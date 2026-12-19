module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import AdderBounds.Fibre
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Independent thinning and the vertex product
The selected edge labels are independent. Degrees need not be:
positive correlation is proved on the finite lattice of subsets.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

def Q (d : ℕ) (β : ℝ) (ν : ℕ) :=
  ∑ i ∈ range (d+1), (d.choose i : ℝ) * β^i * (1-β)^(d-i) * central (ν*i)

def thin (β : ℝ) (I : Finset E) := β^I.card * (1-β)^(Fintype.card E - I.card)

def factor (d : E → Edge V) (ν : ℕ) (v : V) (I : Finset E) :=
  central (ν * (incident d I v).card)


omit [DecidableEq E] in
theorem thin_total (β : ℝ) : ∑ I : Finset E, thin β I = 1 := by
  rw [← powerset_univ]
  unfold thin
  rw [sum_powerset_apply_card (fun n => β^n * (1-β)^(Fintype.card E - n)), card_univ]
  simp_rw [nsmul_eq_mul, mul_comm ((Nat.choose _ _ : ℕ) : ℝ)]
  rw [← add_pow, add_sub_cancel, one_pow]

omit [Fintype E] in
private lemma marginal (J S : Finset E) (β : ℝ) (f : ℕ → ℝ) :
    (∑ I ∈ (S ∪ J).powerset, β^I.card * (1-β)^((S ∪ J).card - I.card) * f (I ∩ J).card) =
      ∑ I ∈ J.powerset, β^I.card * (1-β)^(J.card-I.card) * f I.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [empty_union]
    refine sum_congr rfl fun I hI => ?_
    rw [inter_eq_left.mpr (mem_powerset.mp hI)]
  | @insert a S _ ih =>
    rw [insert_union]
    by_cases h : a ∈ S ∪ J
    · rwa [insert_eq_of_mem h]
    have ha : a ∉ J := fun he => h (mem_union_right _ he)
    rw [sum_powerset_insert h, ← sum_add_distrib, ← ih]
    refine sum_congr rfl fun I hI => ?_
    have hsub := mem_powerset.mp hI
    have hni : a ∉ I := fun he => h (hsub he)
    have hle := card_le_card hsub
    have hi : insert a I ∩ J = I ∩ J := by ext i; by_cases he : i = a <;> simp [he, ha]
    rw [hi, card_insert_of_notMem hni, card_insert_of_notMem h,
      Nat.add_sub_add_right, show (S ∪ J).card+1-I.card = (S ∪ J).card-I.card+1 by omega,
      pow_succ, pow_succ]
    ring

lemma mean_inter (J : Finset E) (β : ℝ) (f : ℕ → ℝ) :
    (∑ I, thin β I * f (I ∩ J).card) =
      ∑ i ∈ range (J.card+1), (J.card.choose i : ℝ) * β^i * (1-β)^(J.card-i) * f i := by
  have h := marginal J univ β f
  rw [show univ ∪ J = univ by ext; simp, powerset_univ, card_univ, sum_powerset_apply_card
    (fun i => β^i * (1-β)^(J.card-i) * f i)] at h
  unfold thin
  rw [h]
  simp [nsmul_eq_mul, mul_assoc]

theorem mean_factor (d : E → Edge V) (β : ℝ) (ν : ℕ) (v : V) :
    (∑ I, thin β I * factor d ν v I) = Q (incident d univ v).card β ν := by
  have hh (I : Finset E) : incident d I v = I ∩ incident d univ v := by
    ext e
    simp [incident]
  unfold factor Q
  exact (sum_congr rfl fun I _ => by rw [hh I]).trans
    (mean_inter (incident d univ v) β (fun i => central (ν*i)))

omit [DecidableEq E] in
lemma thin_nonneg {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (I : Finset E) : 0 ≤ thin β I :=
  mul_nonneg (pow_nonneg hβ _) (pow_nonneg (sub_nonneg.mpr hβ') _)

private lemma log_modular (β : ℝ) (A B : Finset E) :
    thin β A * thin β B = thin β (A ∪ B) * thin β (A ∩ B) := by
  have h := card_union_add_card_inter A B
  have h' : (Fintype.card E - A.card) + (Fintype.card E - B.card) =
      (Fintype.card E - (A ∪ B).card) + (Fintype.card E - (A ∩ B).card) := by
    have := card_le_univ A
    have := card_le_univ B
    have := card_le_univ (A ∩ B)
    have := card_le_univ (A ∪ B)
    omega
  unfold thin
  rw [mul_mul_mul_comm, mul_mul_mul_comm (β^(A ∪ B).card), ← pow_add, ← pow_add, ← pow_add,
    ← pow_add, h, h']

lemma correlation {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (f g : Finset E → ℝ) (hf : Antitone f) (hg : Antitone g)
    (hf' : 0 ≤ f) (hg' : 0 ≤ g) :
    (∑ I, thin β I * f I) * (∑ I, thin β I * g I) ≤ ∑ I, thin β I * (f I * g I) := by
  have h := fkg (f ∘ OrderDual.ofDual) (g ∘ OrderDual.ofDual)
    ((thin (E := E) β) ∘ OrderDual.ofDual) (fun I => thin_nonneg hβ hβ' I)
    (fun I => hf' I) (fun I => hg' I) hf.dual_left hg.dual_left
    (fun A B => (log_modular β A B).le)
  change (∑ I, thin β I * f I) * (∑ I, thin β I * g I) ≤
    (∑ I : Finset E, thin β I) * ∑ I, thin β I * (f I * g I) at h
  rwa [thin_total, one_mul] at h

omit [DecidableEq E] [Fintype E] in
private lemma factor_anti (d : E → Edge V) (ν : ℕ) (v : V) : Antitone (factor d ν v) := by
  intro I J h
  refine central_antitone (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact filter_subset_filter _ h

private lemma product_factors (d : E → Edge V) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (ν : ℕ) (S : Finset V) :
    (∏ v ∈ S, ∑ I, thin β I * factor d ν v I) ≤
      ∑ I, thin β I * ∏ v ∈ S, factor d ν v I := by
  induction S using Finset.induction_on with
  | empty => simp [thin_total]
  | @insert v S hv ih =>
    simp_rw [prod_insert hv]
    have h0 (w : V) : 0 ≤ factor d ν w := fun _ => central_nonneg _
    refine le_trans (mul_le_mul_of_nonneg_left ih
      (sum_nonneg fun I _ => mul_nonneg (thin_nonneg hβ hβ' I) (h0 v I))) ?_
    refine correlation hβ hβ' _ (fun I => ∏ w ∈ S, factor d ν w I)
      (factor_anti d ν v) ?_ (h0 v) (fun I => prod_nonneg fun w _ => h0 w I)
    intro A B h
    exact prod_le_prod₀ (fun w _ => h0 w B) fun w _ => factor_anti d ν w h

theorem retention_power [Fintype V] (d : E → Edge V) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (ν k : ℕ) (hr : ∀ v, (incident d univ v).card = k) :
    Q k β ν ^ Fintype.card V ≤ ∑ I, thin β I * ∏ v, factor d ν v I := by
  have h := product_factors d hβ hβ' ν univ
  simpa only [mean_factor, hr, prod_const, card_univ] using h

end AdderBounds.Graph
