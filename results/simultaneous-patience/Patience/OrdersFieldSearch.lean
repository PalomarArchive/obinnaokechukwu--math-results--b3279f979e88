module
public import Patience.OrdersGreedyBudget
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Finding a ternary irreducible with bounded coefficient-word arithmetic
The executable test multiplies candidate factor words. Its correctness uses
the degree characterization of irreducibility; no oracle for irreducibility
or for arithmetic in a noncanonical splitting field is used by the search. -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Polynomial Finset

abbrev K := ZMod 3
abbrev Word (a : ℕ) := Fin a → K
abbrev Monics (a : ℕ) := {p : K[X] // p.Monic ∧ p.natDegree=a}

noncomputable def monicWords (a : ℕ) : Monics a ≃ Word a :=
  (monicEquivDegreeLT (R:=K) a).trans (degreeLTEquiv K a).toEquiv
noncomputable def poly {a : ℕ} (w : Word a) : Monics a := (monicWords a).symm w

def lower {a : ℕ} (w : Word a) (i : ℕ) : K := if h : i<a then w ⟨i,h⟩ else 0
def monicCoeff {a : ℕ} (w : Word a) (i : ℕ) : K := if i=a then 1 else lower w i

theorem word_coeff {a : ℕ} (w : Word a) (i : ℕ) : (poly w).val.coeff i = monicCoeff w i := by
  let z := (degreeLTEquiv K a).symm w
  change (X^a+(z:K[X])).coeff i = _
  rw [coeff_add,coeff_X_pow]
  by_cases h : i<a
  · have hz := congrFun ((degreeLTEquiv K a).apply_symm_apply w) ⟨i,h⟩
    change ((z:K[X]).coeff i) = w ⟨i,h⟩ at hz
    simp [h,h.ne,hz,monicCoeff,lower]
  · have hz : (z:K[X]).coeff i=0 := coeff_eq_zero_of_degree_lt
      ((mem_degreeLT.mp z.property).trans_le (by exact_mod_cast Nat.le_of_not_gt h))
    simp [monicCoeff,lower,h,hz]

def productCoeff (u v : ℕ → K) (t : ℕ) : K :=
  ∑ e ∈ range (t+1), u e * v (t-e)

theorem productCoeff_poly (u v : K[X]) (t : ℕ) :
    (u*v).coeff t = productCoeff u.coeff v.coeff t := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- The only polynomial operation used in the factor test: compare at
most a+1 coefficients of one product. -/
def isProduct {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) : Bool :=
  decide (∀ t : Fin (a+1), monicCoeff w t = productCoeff (monicCoeff u) (monicCoeff v) t)

theorem isProduct_iff {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d) (v : Word (a-d)) :
    isProduct w u v = true ↔ (poly w).val = (poly u).val * (poly v).val := by
  rw [isProduct,decide_eq_true_eq]
  have hn : ((poly u).val*(poly v).val).natDegree = a := by
    rw [(poly u).property.1.natDegree_mul (poly v).property.1,(poly u).property.2,(poly v).property.2]
    omega
  constructor
  · intro h
    ext i
    by_cases hi : i < a+1
    · rw [productCoeff_poly,word_coeff]
      simpa only [←funext (word_coeff u),←funext (word_coeff v)] using h ⟨i,hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [(poly w).property.2]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hn]; omega)]
  · intro he t
    rw [←word_coeff,←funext (word_coeff u),←funext (word_coeff v),←productCoeff_poly,he]

def accept {a : ℕ} (w : Word a) : Bool :=
  decide (∀ d : Fin a, d.val ≠ 0 → ∀ u : Word d.val, ∀ v : Word (a-d.val), isProduct w u v = false)

theorem accept_iff {a : ℕ} (ha : 0<a) (w : Word a) : accept w = true ↔ Irreducible (poly w).val := by
  rw [accept,decide_eq_true_eq,(poly w).property.1.irreducible_iff_natDegree]
  have hne : (poly w).val ≠ 1 := by intro h; have he := (poly w).property.2; simp [h] at he; omega
  have ht {d : ℕ} (hd : d<a) (u : Word d) (v : Word (a-d)) :
      isProduct w u v = false ↔ (poly w).val ≠ (poly u).val*(poly v).val := by
    change _ ↔ ¬((poly w).val=(poly u).val*(poly v).val)
    rw [←isProduct_iff hd.le w u v]
    cases isProduct w u v <;> simp
  constructor
  · intro h
    refine ⟨hne,?_⟩
    intro f g hf hg he
    by_contra! hn
    have hd : f.natDegree+g.natDegree=a := by rw [←hf.natDegree_mul hg,he,(poly w).property.2]
    have hd' : f.natDegree < a := by omega
    let u := monicWords f.natDegree ⟨f,hf,rfl⟩
    let v := monicWords (a-f.natDegree) ⟨g,hg,by omega⟩
    have hbad := (ht hd' u v).mp (h ⟨_,hd'⟩ hn.1 u v)
    have hu : (poly u).val=f := congrArg Subtype.val ((monicWords _).symm_apply_apply _)
    have hv : (poly v).val=g := congrArg Subtype.val ((monicWords _).symm_apply_apply _)
    rw [hu,hv] at hbad
    exact hbad he.symm
  · rintro ⟨_,h⟩ d hd u v
    apply (ht d.isLt u v).mpr
    intro he
    rcases h _ _ (poly u).property.1 (poly v).property.1 he.symm with hh|hh
    · exact hd ((poly u).property.2.symm.trans hh)
    · have hh' := (poly v).property.2.symm.trans hh
      have := d.isLt; omega

theorem exists_accepted {a : ℕ} (ha : 0<a) : ∃ w : Word a, accept w = true := by
  let F := GaloisField 3 a
  let pb := Field.powerBasisOfFiniteOfSeparable K F
  let p : K[X] := minpoly K pb.gen
  have hdeg : p.natDegree = a := pb.natDegree_minpoly.trans (pb.finrank.symm.trans (GaloisField.finrank 3 ha.ne'))
  let w := monicWords a ⟨p,minpoly.monic pb.isIntegral_gen,hdeg⟩
  have he : (poly w).val=p := congrArg Subtype.val ((monicWords _).symm_apply_apply _)
  exact ⟨w,(accept_iff ha w).mpr (he ▸ minpoly.irreducible pb.isIntegral_gen)⟩

theorem word_count (a : ℕ) : Fintype.card (Word a) = 3^a := by simp [Word,K]

/-- Pairs of monic factors at each degree split use just 3^a words in
total, not an enumeration of multiplication tables on the field. -/
theorem factor_pair_count {a d : ℕ} (hd : d ≤ a) :
    Fintype.card (Word d × Word (a-d)) = 3^a := by
  rw [Fintype.card_prod,word_count,word_count,←pow_add]; congr 1; omega

end Patience.Orders.FieldSearch
