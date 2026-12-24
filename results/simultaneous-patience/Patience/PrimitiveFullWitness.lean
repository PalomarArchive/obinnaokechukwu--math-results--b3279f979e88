module
public import Patience.PrimitiveCertificate
public import Patience.PrimitiveMarginal

/-! # Fixed circuit events in the full h-row sample space -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- Matrix formed by all actual sampled sparse columns. -/
@[expose] public def sparseMatrix {h n : ℕ} (base sign : Fin n → Fin h → ℤ) (x : Fin n → Fin h → Bool) :
    Matrix (Fin h) (Fin n) ℤ := Matrix.of fun i j => sparseColumn (base j) (sign j) (x j) i

/-- Fixed, unordered support and pivot-column choices; the extra column singles out
an observed list of prime divisors. All columns are tested (discarding revealed
columns in the probability bound can only enlarge the event). -/
@[expose] public def certEvent {h n t : ℕ} (Y : Matrix (Fin h) (Fin n) ℤ)
    (r : Fin (t+1) ↪ Fin h) (j : Fin t ↪ Fin n) (k : Fin n) : Prop :=
  let W := circuitRows Y r j
  let col := fun l i => Y (r i) l
  ∃ P ∈ witnessModuli W (col k), ∀ l, ∑ i, (cofactor W i : ZMod P)*(col l i : ZMod P) = 0

private theorem mono_event {a : Type} [Fintype a] (μ : FiniteLaw a) {E F : a → Prop}
    (hf : ∀ z, E z → F z) : μ.prob E ≤ μ.prob F := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro z _
  by_cases h : E z
  · simp [h,hf z h]
  · simp only [h,ite_false]; by_cases H : F z <;> simp [H,μ.nonneg]

/-- A bound for an actual circuit event on t+1 rows of the full h-by-n array; all
other rows have been marginalized, not taken to be zero. -/
public theorem full_fixed_sparse_probability {t n h : ℕ} (hh : 42 ≤ h) (hth : t+1 ≤ h)
    (r : Fin (t+1) ↪ Fin h) (j : Fin t ↪ Fin n) (k : Fin n)
    (base sign : Fin n → Fin h → ℤ) (hsgn : ∀ j i, sign j i = 1 ∨ sign j i = -1)
    (hb : ∀ j i (b : Bool), |((base j i + if b then sign j i else 0 : ℤ):ℝ)| ≤ Real.exp (20*(h:ℝ)))
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    (independent (fun _ : Fin n => bits (Fin h) u hu.le (by linarith))).prob
      (fun x => certEvent (sparseMatrix base sign x) r j k) ≤
      (h^3+1:ℕ)*Real.exp (-min (((t+1:ℕ):ℝ)*u) 1/8)^(n-(t+1)) := by
  classical
  let S := insert k (Finset.univ.map j)
  let w (i : Fin t) : S := ⟨j i,Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let k' : S := ⟨k,Finset.mem_insert_self ..⟩
  let base' (l : Fin n) := base l ∘ r
  let sign' (l : Fin n) := sign l ∘ r
  let mu := bits (Fin h) u hu.le (by linarith)
  let nu := bits (Fin (t+1)) u hu.le (by linarith)
  let E := fun (x : Fin n → Fin (t+1) → Bool) =>
    let W := witnessRows S w base' sign' (fun z => x z)
    let col := fun l => sparseColumn (base' l) (sign' l) (x l)
    ∃ P ∈ witnessModuli W (col k), ∀ l : {l // l ∉ S},
      ∑ i, (cofactor W i : ZMod P)*(col l i : ZMod P) = 0
  have hcover (x : Fin n → Fin h → Bool) (hx : certEvent (sparseMatrix base sign x) r j k) :
      E (fun l => x l ∘ r) := by
    obtain ⟨P,hP,H⟩ := hx
    exact ⟨P,hP,fun l => H l.val⟩
  have hmar : (independent (fun _ : Fin n => mu)).prob (fun x => E (fun l => x l ∘ r)) =
      (independent (fun _ : Fin n => nu)).prob E := by
    apply independent_marginal (fun _ => mu) (fun _ => nu) (fun _ x => x ∘ r) _ E
    intro l y
    exact (iid_selected_rows (coin u hu.le (by linarith)) r (fun z => z=y)).trans (prob_single nu y)
  have ht := fixed_sparse_witness_probability hh hth S w k' base' sign' (fun l i => hsgn l (r i))
    (fun l i x => hb l (r i) (x i)) u hu hu'
  have hn : S.card ≤ t+1 := (Finset.card_insert_le ..).trans (by simp)
  have hpow : n-(t+1) ≤ Fintype.card {l // l ∉ S} := by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_fin]; omega
  have hsign := le_min (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (t+1)) hu.le) (zero_le_one' ℝ)
  have hle : Real.exp (-min (((t+1:ℕ):ℝ)*u) 1/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (((mono_event _ hcover).trans_eq hmar).trans ht).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Real.exp_nonneg _) hle hpow) (by positivity))

end Patience.Primitive
