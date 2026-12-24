module
public import Patience.OrdersFieldSearch

/-! # Finite coefficient words identify a concrete quotient field -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Polynomial

def words : (n : ℕ) → List (Word n)
  | 0 => [Fin.elim0]
  | n+1 => (words n).flatMap (fun u => [Fin.cons 0 u,Fin.cons 1 u,Fin.cons 2 u])

theorem words_mem {a : ℕ} (w : Word a) : w ∈ words a := by
  induction a with
  | zero => simpa [words] using (funext (fun i : Fin 0 => i.elim0) : w=Fin.elim0)
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨Fin.tail w,ih _,?_⟩
    have he := Fin.cons_self_tail w
    have hz : ∀ x : K,x=0 ∨ x=1 ∨ x=2 := by decide
    rcases hz (w 0) with h|h|h <;> rw [h] at he <;> simp [he]

theorem words_length (a : ℕ) : (words a).length = 3^a := by
  induction a with
  | zero => rfl
  | succ n ih =>
    simp only [words,List.length_flatMap,List.length_cons,List.length_nil]
    simp [ih,pow_succ,Nat.mul_comm]

def findModulus (a : ℕ) := (words a).find? accept

theorem findModulus_spec {a : ℕ} (ha : 0<a) :
    ∃ w : Word a, findModulus a = some w ∧ Irreducible (poly w).val := by
  obtain ⟨w,hw⟩ := exists_accepted ha
  cases e : findModulus a with
  | none =>
    exact False.elim ((List.find?_eq_none.mp e) w (words_mem w) hw)
  | some u => exact ⟨u,rfl,(accept_iff ha u).mp (List.find?_some e)⟩

noncomputable def rawPoly {a : ℕ} (w : Word a) : K[X] := (degreeLTEquiv K a).symm w

theorem raw_degree {a : ℕ} (w : Word a) : (rawPoly w).degree < a :=
  mem_degreeLT.mp (((degreeLTEquiv K a).symm w).property)

theorem raw_coeff {a : ℕ} (w : Word a) (i : ℕ) : (rawPoly w).coeff i = lower w i := by
  by_cases h : i<a
  · rw [lower,dite_eq_left h]
    exact congrFun ((degreeLTEquiv K a).apply_symm_apply w) ⟨i,h⟩
  · rw [coeff_eq_zero_of_degree_lt ((raw_degree w).trans_le (by exact_mod_cast Nat.le_of_not_gt h))]
    simp [lower,h]

theorem exists_raw {a : ℕ} {p : K[X]} (hp : p.degree<a) : ∃ w : Word a, rawPoly w = p :=
  ⟨(degreeLTEquiv K a) ⟨p,mem_degreeLT.mpr hp⟩,
    congrArg Subtype.val ((degreeLTEquiv K a).symm_apply_apply _)⟩

theorem raw_add {a : ℕ} (u v : Word a) : rawPoly (u+v) = rawPoly u + rawPoly v :=
  congrArg Subtype.val ((degreeLTEquiv K a).symm.map_add u v)
theorem raw_sub {a : ℕ} (u v : Word a) : rawPoly (u-v) = rawPoly u - rawPoly v :=
  congrArg Subtype.val ((degreeLTEquiv K a).symm.map_sub u v)

noncomputable def liftWord {a : ℕ} (m w : Word a) := AdjoinRoot.mk (poly m).val (rawPoly w)

theorem lift_bijective {a : ℕ} (m : Word a) : Function.Bijective (liftWord m) := by
  have hm := (poly m).property.1
  have hdeg : (poly m).val.degree=(a:ℕ) := by rw [degree_eq_natDegree hm.ne_zero,(poly m).property.2]
  have hred (w : Word a) :
      AdjoinRoot.modByMonicHom hm (liftWord m w) = rawPoly w := by
    rw [liftWord,AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff hm).mpr (hdeg ▸ raw_degree w)]
  constructor
  · intro u v he
    have hh := congrArg (AdjoinRoot.modByMonicHom hm) he
    rw [hred,hred] at hh
    exact (degreeLTEquiv K a).symm.injective (Subtype.ext hh)
  · intro x
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨w,hw⟩ := exists_raw (a:=a) (p:=p %ₘ (poly m).val)
      (hdeg ▸ degree_modByMonic_lt p hm)
    refine ⟨w,?_⟩
    rw [liftWord,hw,←AdjoinRoot.modByMonicHom_mk hm p]
    exact AdjoinRoot.mk_leftInverse hm _

theorem lift_sub {a : ℕ} (m u v : Word a) :
    liftWord m (u-v)=liftWord m u-liftWord m v := by simp [liftWord,raw_sub]

end Patience.Orders.FieldSearch
