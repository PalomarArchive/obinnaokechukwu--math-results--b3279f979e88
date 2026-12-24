module
public import Patience.PrimitiveObservedPrefix
public import Patience.PrimitiveSupportPhase

/-! # Propagating sparse support and filtering observable failures -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- Simultaneous support failure at a specified integer prefix. -/
public def badSupport {h r : ℕ} (M : Matrix (Fin h) (Fin r) ℤ) (g : ℕ) : Prop :=
  ∃ (p : ℕ) (_ : p.Prime) (v : Fin h → ZMod p), v ≠ 0 ∧
    v ᵥ* M.map (Int.castRingHom (ZMod p))=0 ∧ (rowSupport v).card ≤ g

/-- Quantitative support invariant for one field. -/
public def normalOK {h r : ℕ} (M : Matrix (Fin h) (Fin r) ℤ) (p g : ℕ) : Prop :=
  ∀ v : Fin h → ZMod p, v≠0 → v ᵥ* M.map (Int.castRingHom (ZMod p))=0 →
    g ≤ (rowSupport v).card

/-- Normals to a longer observed prefix are also normals to its earlier prefix. -/
public theorem support_propagates {h r n g p : ℕ} (X : ℕ → Fin h → ℤ) (hnr : n≤r)
    (hp : p.Prime) (hg : ¬ badSupport (headMatrix X n) g) :
    normalOK (headMatrix X r) p (g+1) := by
  intro v hv H
  by_contra! hs
  apply hg
  exact ⟨p,hp,v,hv,funext (fun j => congrFun H (Fin.castLE hnr j)),by omega⟩

/-- The common actual trajectory used to compare the real determinant and modular
rank events. -/
@[expose] public noncomputable def path {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool)
    (x : Draw h s t f) := chronological (fun z => (sampledMatrix q S x).col z)

public theorem support_path_bound {h s t f q : ℕ} (hh : 42 ≤ h) (hq : 0 < q)
    (hlq : Real.log q ≤ h) (hs : h/2 ≤ s) (S : Fin h → Fin s → Bool)
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) (hk : 1024*Real.log h ≤ u*h) :
    (experiment (s:=s) (t:=t) (f:=f) (by omega : 0<h) u hu.le (by linarith)).prob
      (fun x => badSupport (headMatrix (path q S x) (h/2)) (h/65536)) ≤ supportFailure h := by
  have he (x : Draw h s t f) : headMatrix (path q S x) (h/2) =
      (sampledMatrix q S x).submatrix id (fun j : Fin (h/2) => .inl (Fin.castLE hs j)) := by
    ext i j
    have eq := congrFun (chronological_at (fun z => (sampledMatrix q S x).col z) (.inl (Fin.castLE hs j))) i
    exact eq
  simp only [he,badSupport]
  exact phase_support_bound hh hq hlq hs S u hu hu' hk

/-- The actual conditional loss test in the original product law for one fixed small
prime. Guards are evaluated from the old columns; when the guard fails it cannot
cause a charged loss. -/
public theorem fixed_charge_at {s t f h : ℕ} (hh : 0<h) (q : ℕ)
    (S : Fin h → Fin s → Bool) (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (j : Phase s t f) (p : ℕ) (guard : Matrix (Fin h) (Fin (timeOf j)) ℤ → Prop)
    (c : ℝ) (hc : 0≤c)
    (H : ∀ (M : Matrix (Fin h) (Fin (timeOf j)) ℤ), guard M →
      (independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j)).prob
        (fun y => (fun i => (physicalColumn q S j y i : ZMod p)) ∈
          (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ c) :
    (experiment (s:=s) (t:=t) (f:=f) hh u hu hu').prob (fun x =>
      let M := headMatrix (path q S x) (timeOf j)
      guard M ∧ (fun i => (sampledMatrix q S x i j : ZMod p)) ∈
        (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ c := by
  classical
  let code := @physicalColumn h s t f q S
  let obs := observedPrefix code j
  let L := fun y => if guard (obs y) then ({p} : Finset ℕ) else ∅
  let μ := fun (z : Phase s t f) => independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos hh) u hu hu' z)
  have hcard y : (L y).card ≤ 1 := by dsimp [L]; split <;> simp
  let E := fun y p (w : Fin h → EntryChoice (h^20) j) =>
    (fun i => (code j w i : ZMod p)) ∈ ((obs y).map (Int.castRingHom (ZMod p))).mulVecLin.range
  have he y b (hm : b∈L y) : (μ j).prob (E y b) ≤ c := by
    by_cases hg : guard (obs y)
    · have hp : b=p := by simpa [L,hg] using hm
      subst b; exact H (obs y) hg
    · simp [L,hg] at hm
  have hb := next_from_list μ j L 1 hcard E c hc he
  rw [Nat.cast_one,one_mul] at hb
  convert hb using 1
  apply prob_congr; intro x
  have eq := observedPrefix_eq code j x
  simp only [code,physicalColumn_eq] at eq
  by_cases G : guard (headMatrix (path q S x) (timeOf j)) <;>
    simp [L,E,obs,code,eq,physicalColumn_eq,path] at G ⊢ <;> simp [G]

end Patience.Primitive
