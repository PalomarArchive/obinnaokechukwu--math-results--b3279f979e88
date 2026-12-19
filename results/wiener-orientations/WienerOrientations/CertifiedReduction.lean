module

public import WienerOrientations.Encoding
public import WienerOrientations.Verification

@[expose] public section

/-! Corollary 6.2, the composable reduction. The external theorem of
Garey–Johnson–Stockmeyer is not added as a Lean axiom. -/
namespace WienerOrientations
namespace Encoding

open Verification Finset
variable {n m s : ℕ} {H : SimpleGraph (Fin n)}

/-- Test membership by a scan of the supplied finite endpoint array. -/
def edgeTest (rows : List (Row n m s)) (x y : Vertex n m s) : Bool :=
  decide (x ≠ y ∧ ((x,y) ∈ rows ∨ (y,x) ∈ rows))

theorem edgeTest_iff (rows : List (Row n m s)) (x y : Vertex n m s) :
    edgeTest rows x y = true ↔ (readGraph rows).Adj x y := by
  rw [edgeTest, decide_eq_true_eq, readGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hn,hr|hr⟩
    · exact ⟨⟨(x,y),hr,rfl⟩,hn⟩
    · exact ⟨⟨(y,x),hr,Sym2.eq_swap⟩,hn⟩
  · rintro ⟨⟨⟨a,b⟩,hr,he⟩,hn⟩
    change s(a,b) = s(x,y) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hn,.inl hr⟩
    · exact ⟨hn,.inr hr⟩

def checkRows (g t : ℕ) (rows : List (Row n m s)) (c : Certificate (Vertex n m s)) : Check :=
  letI : DecidableRel (readGraph rows).Adj :=
    fun x y => decidable_of_iff (edgeTest rows x y = true) (edgeTest_iff rows x y)
  verify (readGraph rows) g t c

/-- One color, n arc bits and n levels per vertex, in numbered row order. -/
def cells (c : Certificate (Fin n)) : List ℕ :=
  (List.finRange n).flatMap fun x =>
    (c.color x).val :: ((List.finRange n).flatMap fun y =>
      [if c.arcs x y then 1 else 0, (c.d x y).val])

theorem cells_spec (c : Certificate (Fin n)) :
    (cells c).length = n*(2*n+1) ∧ ∀ z ∈ cells c, z ≤ n+2 := by
  constructor
  · simp [cells, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm 2 n]
  · simp only [cells,List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,
      List.not_mem_nil,or_false]
    rintro z ⟨x,rfl|⟨y,rfl|rfl⟩⟩
    · omega
    · split <;> omega
    · have h := (c.d x y).isLt
      have hn := Fintype.card_fin n
      omega

theorem numbered_input (H : SimpleGraph (Fin n)) :
    Nonempty (EdgeNames H (Fin (edgeCount H))) := by
  classical
  obtain ⟨e⟩ := EdgeNames.exists_names H
  let f : Fin (edgeCount H) ≃ H.edgeSet := (Fintype.equivFinOfCardEq e.card).symm
  refine ⟨e.left ∘ f,e.right ∘ f,fun i => e.adj _,?_,
    fun i j h => f.injective (e.unique _ _ h)⟩
  intro x y h
  obtain ⟨a,ha⟩ := e.cover x y h
  exact ⟨f.symm a, by simpa using ha⟩

theorem certified_reduction (e : EdgeNames H (Fin m)) (g : ℕ) (hg : 3 ≤ g) (k : Fin (m+1)) :
    let s := lengthFor g
    (∃ b : Fin n → Bool, k.val ≤ (univ.filter fun a => b (e.left a) ≠ b (e.right a)).card) ↔
      ∃ c, (checkRows g (target s k) (emit e s) c).passed = true := by
  let rows := emit e (lengthFor g)
  let : DecidableRel (readGraph rows).Adj :=
    fun x y => decidable_of_iff (edgeTest rows x y = true) (edgeTest_iff rows x y)
  change _ ↔ ∃ c, (verify (readGraph rows) g (target (lengthFor g) k) c).passed = true
  rw [Verification.result]
  obtain ⟨hc,hg',hth,_⟩ := reduction e g hg k
  unfold maxCut at hth
  rw [Subsingleton.elim (fun a b : Fin n => Classical.propDecidable (a = b)) (instDecidableEqFin n)] at hth
  let f := fun b : Fin n → Bool => (univ.filter fun a => b (e.left a) ≠ b (e.right a)).card
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨hc,hg',hth.mpr (hb.trans (Finset.le_sup (f := f) (mem_univ b)))⟩
  · rintro ⟨_,_,h⟩
    obtain ⟨b,_,he⟩ := Finset.exists_mem_eq_sup univ univ_nonempty f
    exact ⟨b, (hth.mp h).trans he.le⟩

theorem row_test_bound (g t : ℕ) (rows : List (Row n m s)) (c : Certificate (Vertex n m s)) :
    let v := size n m s
    (checkRows g t rows c).count ≤ 4*v^3 + 6*v^2 + v + 1 + g*(v+1)^g*(1+2*g^2) := by
  let : DecidableRel (readGraph rows).Adj :=
    fun x y => decidable_of_iff (edgeTest rows x y = true) (edgeTest_iff rows x y)
  simpa only [checkRows, Vertex, Fintype.card_fin] using Verification.test_bound (readGraph rows) g t c

end Encoding
end WienerOrientations
