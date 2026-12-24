module
public import OrdinalGraphEmbeddings.PositiveDimensions
public import OrdinalGraphEmbeddings.InfiniteRamsey
public import OrdinalGraphEmbeddings.SortedArcs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic.FinCases
import all OrdinalGraphEmbeddings.OutputColor
import all OrdinalGraphEmbeddings.Interface
import all OrdinalGraphEmbeddings.AlternatingWalk
import all OrdinalGraphEmbeddings.SortedArcs
import all OrdinalGraphEmbeddings.Product

/-! # Geometric corollaries of the ordinal product representation
The manuscript's convention paragraph, finite-graph observation, and
strict-class and arc-only dimension corollaries. -/
public section
open scoped Ordinal
universe u v
namespace OrdinalGraphEmbeddings

private def pairOrderEmbedding {a b : ℕ} (h : a<b) : Fin 2 ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun j ↦ if j=0 then a else b) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

/-- No infinite sequence of distinct vertices of the true opposition graph
is pairwise adjacent. -/
theorem ordinalProduct_no_infinite_clique_sequence {r : ℕ} {α : Ordinal.{u}}
    (f : ℕ → ProductVertex r α)
    (hf : ∀ a b, a<b → (ordinalProductGraph r α).Adj (f a) (f b)) : False := by
  classical
  have hdrop (a b : ℕ) (h : a<b) : ∃ i : Fin r, f b i < f a i := by
    obtain ⟨_,i,_,hi⟩ := hf a b h
    exact ⟨i,hi⟩
  let color (B : {B : Finset ℕ // B.card=2}) : Fin r :=
    let e := B.val.orderEmbOfFin B.property
    (hdrop (e 0) (e 1) (e.strictMono (by decide))).choose
  obtain ⟨M,_,hM,j,hmono⟩ := infiniteRamsey 2 Set.univ Set.infinite_univ color
  let _ : Infinite M := Set.infinite_coe_iff.mpr hM
  let m := Nat.orderEmbeddingOfSet M
  have hm (n : ℕ) : m n∈M := (Nat.orderEmbeddingOfSet_range M) ▸ ⟨n,rfl⟩
  apply noInfiniteStrictDescent (fun n ↦ f (m n) j)
  intro n
  let e := pairOrderEmbedding (m.strictMono (Nat.lt_succ_self n))
  let B := entryFinset e
  have hBM : (B.val : Set ℕ) ⊆ M := (entryFinset_subset_iff e M).mpr (by
    intro i
    fin_cases i
    · exact hm n
    · exact hm (n+1))
  have hc : color B=j := hmono B.val B.property hBM
  have h := (hdrop (B.val.orderEmbOfFin B.property 0) (B.val.orderEmbOfFin B.property 1)
    ((B.val.orderEmbOfFin B.property).strictMono (by decide))).choose_spec
  change f (B.val.orderEmbOfFin B.property 1) (color B) <
    f (B.val.orderEmbOfFin B.property 0) (color B) at h
  rw [hc,entryFinset_sorted] at h
  exact h

/-- The actual ordinal incomparability graph has only finite cliques. -/
theorem ordinalProduct_clique_finite {r : ℕ} {α : Ordinal.{u}}
    (S : Set (ProductVertex r α)) (hS : (ordinalProductGraph r α).IsClique S) : S.Finite := by
  by_contra h
  let e := (Set.Infinite.natEmbedding S h)
  apply ordinalProduct_no_infinite_clique_sequence (fun n ↦ (e n).val)
  intro a b hab
  exact hS (e a).property (e b).property (fun he ↦ hab.ne (e.injective (Subtype.ext he)))

/-- The literal antidiagonal i ↦ (i,n−1−i) in T₂(n). -/
def finiteAntidiagonal {n : ℕ} (i : Fin n) : ProductVertex 2 (n : Ordinal.{u}) :=
  fun j ↦ if j=0 then ⟨i.val, by change (i.val : Ordinal.{u}) < (n : Ordinal.{u}); exact_mod_cast i.isLt⟩
    else ⟨(n-1-i.val : ℕ),by change ((n-1-i.val : ℕ):Ordinal.{u}) < (n:Ordinal.{u}); exact_mod_cast (show n-1-i.val<n by omega)⟩

theorem finiteAntidiagonal_injective (n : ℕ) :
    Function.Injective (finiteAntidiagonal.{u} (n:=n)) := by
  intro i j h
  have he := congrArg (fun x : ProductVertex 2 (n : Ordinal.{u}) ↦ (x 0).val) h
  change (i.val : Ordinal.{u})=(j.val : Ordinal.{u}) at he
  exact Fin.ext (by exact_mod_cast he)

theorem finiteAntidiagonal_adj {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (ordinalProductGraph 2 (n : Ordinal.{u})).Adj (finiteAntidiagonal i) (finiteAntidiagonal j) := by
  have forward {i j : Fin n} (h : i<j) :
      (ordinalProductGraph 2 (n : Ordinal.{u})).Adj (finiteAntidiagonal i) (finiteAntidiagonal j) := by
    refine ⟨0,1,?_,?_⟩
    · change (i.val : Ordinal.{u})<(j.val : Ordinal.{u})
      exact_mod_cast h
    · change ((n-1-j.val : ℕ):Ordinal.{u}) < ((n-1-i.val : ℕ):Ordinal.{u})
      exact_mod_cast (show n-1-j.val < n-1-i.val by omega)
  rcases lt_or_gt_of_ne h with h|h
  · exact forward h
  · exact (forward h).symm

theorem finiteAntidiagonal_clique (n : ℕ) :
    (ordinalProductGraph 2 (n : Ordinal.{u})).IsClique
      (Set.range (finiteAntidiagonal.{u} (n:=n))) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  exact finiteAntidiagonal_adj (fun he ↦ h (congrArg finiteAntidiagonal he))

/-- Every graph on a finite n-element vertex set has a weak copy in T₂(n). -/
theorem finiteGraph_embeds_Two {V : Type v} [Fintype V] (G : SimpleGraph V) :
    Nonempty (WeakEmbedding G (ordinalProductGraph 2 ((Fintype.card V:ℕ):Ordinal.{u}))) := by
  classical
  let e := Fintype.equivFin V
  refine ⟨⟨⟨fun x ↦ finiteAntidiagonal (e x),?_⟩, (finiteAntidiagonal_injective _).comp e.injective⟩⟩
  intro x y hxy
  exact finiteAntidiagonal_adj (fun h ↦ hxy.ne (e.injective h))

/-- The symmetrization of the printed *same-direction* comparisons.
The distinct-coordinate condition makes the wrong-sign counterexample stronger. -/
def wrongSignGraph (r : ℕ) (α : Ordinal.{u}) : SimpleGraph (ProductVertex r α) where
  Adj x y := (∃ i j : Fin r,i≠j ∧ x i<y i ∧ x j<y j) ∨
    (∃ i j : Fin r,i≠j ∧ y i<x i ∧ y j<x j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨i,_,_,hi,_⟩|⟨i,_,_,hi,_⟩ <;> exact lt_irrefl (x i) hi⟩

def ordinalDiagonal {r : ℕ} {α : Ordinal.{u}} (hα : Ordinal.omega0≤α) (n : ℕ) :
    ProductVertex r α :=
  fun _ ↦ ⟨n,(Ordinal.natCast_lt_omega0 n).trans_le hα⟩

theorem wrongSign_infinite_clique {r : ℕ} {α : Ordinal.{u}} (hr : 2≤r)
    (hα : Ordinal.omega0≤α) :
    (Set.range (ordinalDiagonal (r:=r) hα)).Infinite ∧
      (wrongSignGraph r α).IsClique (Set.range (ordinalDiagonal (r:=r) hα)) := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hij : i≠j := by intro h;have := congrArg Fin.val h; simp [i,j] at this
  have hinj : Function.Injective (ordinalDiagonal (r:=r) hα) := by
    intro a b h
    have he := congrArg (fun x : ProductVertex r α ↦ (x i).val) h
    change (a:Ordinal.{u})=(b:Ordinal.{u}) at he
    exact_mod_cast he
  refine ⟨Set.infinite_range_of_injective hinj,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
  have hab : a≠b := fun h' ↦ h (congrArg (ordinalDiagonal hα) h')
  rcases lt_or_gt_of_ne hab with h'|h'
  · have hcast : (a:Ordinal.{u})<(b:Ordinal.{u}) := by exact_mod_cast h'
    exact Or.inl ⟨i,j,hij,hcast,hcast⟩
  · have hcast : (b:Ordinal.{u})<(a:Ordinal.{u}) := by exact_mod_cast h'
    exact Or.inr ⟨i,j,hij,hcast,hcast⟩

/-- The literal undirected graph of the one-coordinate-drop arcs. -/
def underlyingArcGraph (r : ℕ) : SimpleGraph (IncreasingTuple ℕ r) where
  Adj x y := (∃ i,DirectedDrop i x y) ∨ (∃ i,DirectedDrop i y x)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨i,hi⟩|⟨i,hi⟩ <;> exact lt_irrefl (x i) hi.2.1⟩

theorem underlyingArcGraph_edge {r : ℕ} (a : DirectedArc r) :
    (underlyingArcGraph r).Adj a.source a.target :=
  Or.inl ⟨a.drop,a.isDrop⟩

def underlyingArcEmbedding {r : ℕ} (hr : 2≤r) :
    WeakEmbedding (underlyingArcGraph r) (ordinalProductGraph r (Ordinal.omega0 : Ordinal.{u})) := by
  refine ⟨⟨natTupleToOrdinal le_rfl,?_⟩,?_⟩
  · rintro x y (⟨i,hi⟩|⟨i,hi⟩)
    · exact directedDrop_ordinal_adj hr le_rfl i hi
    · exact (directedDrop_ordinal_adj hr le_rfl i hi).symm
  · intro x y h
    change natTupleToOrdinal (α:=(Ordinal.omega0 : Ordinal.{u})) le_rfl x = natTupleToOrdinal le_rfl y at h
    ext i
    have he := congrArg (fun a : ProductVertex r (Ordinal.omega0 : Ordinal.{u}) ↦ (a i).val) h
    simp only [natTupleToOrdinal] at he
    exact_mod_cast he

/-- The same arc-colouring obstruction applies directly to the reduced graph. -/
theorem underlyingArc_dimension_lower {r s : ℕ} {β : Ordinal.{u}} (hr : 2≤r)
    (f : underlyingArcGraph r →g ordinalProductGraph s β) : r≤s := by
  classical
  let c (a : DirectedArc r) : Fin s :=
    (by
      obtain ⟨_,i,_,h⟩ := f.map_adj (underlyingArcGraph_edge a)
      exact ⟨i,h⟩ : ∃ i, f a.target i < f a.source i).choose
  apply arcColor_count_lower hr c
  intro arcs meet ⟨j,hj⟩
  apply noInfiniteStrictDescent (fun n ↦ f (arcs n).source j)
  intro n
  rw [← meet n,← hj n]
  exact (show ∃ i : Fin s, f (arcs n).target i<f (arcs n).source i from by
    obtain ⟨_,i,_,hi⟩ := f.map_adj (underlyingArcGraph_edge (arcs n));exact ⟨i,hi⟩).choose_spec

theorem underlyingArc_dimension_exact {r s : ℕ} (hr : 2≤r) :
    (∃ β : Ordinal.{u}, Nonempty (WeakEmbedding (underlyingArcGraph r) (ordinalProductGraph s β))) ↔
      r≤s := by
  constructor
  · rintro ⟨_,⟨f⟩⟩
    exact underlyingArc_dimension_lower hr f.val
  · intro h
    let f := underlyingArcEmbedding.{u} hr
    let g := ordinalProductWeakEmbedding_of_le h (le_rfl : Ordinal.omega0 ≤ (Ordinal.omega0 : Ordinal.{u}))
    exact ⟨_,⟨⟨g.val.comp f.val,g.property.comp f.property⟩⟩⟩


/-- Literal mathematical class T_r, in any fixed host ordinal universe. -/
def InOrdinalProductClass (r : ℕ) {V : Type v} (G : SimpleGraph V) : Prop :=
  ∃ α : Ordinal.{u}, Nonempty (WeakEmbedding G (ordinalProductGraph r α))

/-- Enlarge the ground ordinal first so that zero padding is also valid
for embeddings into the empty ground ordinal. -/
def ordinalGroundEmbedding {r : ℕ} {α β : Ordinal.{u}} (h : α≤β) :
    WeakEmbedding (ordinalProductGraph r α) (ordinalProductGraph r β) := by
  let f (x : ProductVertex r α) : ProductVertex r β :=
    fun i ↦ ⟨(x i).val,(x i).property.trans_le h⟩
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x y hxy
    simp only [ordinalProductGraph] at hxy ⊢
    obtain ⟨i,j,hi,hj⟩ := hxy
    exact ⟨i,j,hi,hj⟩
  · intro x y hxy
    funext i
    exact Subtype.ext (congrArg (fun a : ProductVertex r β ↦ (a i).val) hxy)

theorem ordinalProductClass_mono {r s : ℕ} (hrs : r≤s)
    {V : Type v} {G : SimpleGraph V} (hG : InOrdinalProductClass.{u,v} r G) :
    InOrdinalProductClass.{u,v} s G := by
  obtain ⟨α,⟨f⟩⟩ := hG
  let β := max α Ordinal.omega0
  let g := ordinalGroundEmbedding (le_max_left α Ordinal.omega0) (r:=r)
  let h := ordinalProductWeakEmbedding_of_le hrs (le_max_right α (Ordinal.omega0 : Ordinal.{u}))
  exact ⟨β,⟨⟨h.val.comp (g.val.comp f.val),h.property.comp (g.property.comp f.property)⟩⟩⟩

theorem ordinalProductClass_strict_succ (r : ℕ) (hr : 2≤r) :
    (∀ (V : Type (u+1)) (G : SimpleGraph V), InOrdinalProductClass.{u,u+1} r G →
       InOrdinalProductClass.{u,u+1} (r+1) G) ∧
    InOrdinalProductClass.{u,u+1} (r+1)
      (ordinalProductGraph (r+1) (Ordinal.omega0 : Ordinal.{u})) ∧
    ¬ InOrdinalProductClass.{u,u+1} r
      (ordinalProductGraph (r+1) (Ordinal.omega0 : Ordinal.{u})) := by
  refine ⟨fun _ _ h ↦ ordinalProductClass_mono (Nat.le_succ r) h,
    ⟨_,⟨ordinalProductWeakEmbedding_of_le le_rfl le_rfl⟩⟩,?_⟩
  rintro ⟨β,⟨f⟩⟩
  have h := ordinalProductHom_dimension_le (by omega : 2≤r+1) le_rfl f.val
  omega


end OrdinalGraphEmbeddings
