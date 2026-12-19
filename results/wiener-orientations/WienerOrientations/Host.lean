module

public import WienerOrientations.Minimum
public import WienerOrientations.HostInvariants
public import WienerOrientations.Gap
public import WienerOrientations.RankedBase

@[expose] public section

/-! From the distance comparison to the forcing theorem, including both host variants. -/
namespace WienerOrientations

noncomputable section
open scoped Classical

namespace Layers
variable {V : Type*} [Fintype V] {p N b : ℕ} {dropFirst : Bool}

theorem winners (B : SimpleGraph V) (rank : V → Fin p) (X : Digraph V)
    (hp : 1 ≤ p) (ho : dropFirst = true → 2 ≤ p) (hN : 2 ≤ N) (hb : 0 < b)
    (hoX : Orients B X) (hX : forward rank X) (ht : excess X + b ≤ 2*(N-1))
    (hmin : ∀ U, Orients B U → forward rank U → U ≠ X → excess X + b ≤ excess U) :
    let G := host B rank N dropFirst
    let D := extend rank N dropFirst X
    wiener D = minimum G ∧
    (∀ A, Orients G A → (wiener A = minimum G ↔ A = D ∨ A = reverse D)) ∧
    (∀ A, Orients G A → A ≠ D → A ≠ reverse D → minimum G + b ≤ wiener A) := by
  let G := host B rank N dropFirst
  let D := extend rank N dropFirst X
  obtain ⟨hD,he,_⟩ := extension_preserves hoX hX N dropFirst
  have lose (A) (hA : Orients G A) (hne : A ≠ D) (hr : A ≠ reverse D) :
      wiener D + b ≤ wiener A := by
    rw [wiener_decomposition hD, wiener_decomposition hA,he,add_assoc]
    apply Nat.add_le_add_left
    by_cases hcost : excess A < 2*(N-1)
    · obtain ⟨U,hu,hf,h⟩ := cheap_forces hp ho hN A hA hcost
      have hne' : U ≠ X := by
        rintro rfl
        exact h.elim hne hr
      have e := (extension_preserves hu hf N dropFirst).2.1
      rcases h with rfl|rfl
      · rw [e]
        exact hmin U hu hf hne'
      · rw [excess_reverse,e]
        exact hmin U hu hf hne'
    · omega
  have hminD : wiener D = minimum G := by
    have hu : minimum G ≤ wiener D := Nat.sInf_le (s:={n | ∃ A, Orients G A ∧ wiener A=n}) ⟨D,hD,rfl⟩
    obtain ⟨A,ha,he⟩ := minimum_attained G
    by_cases h1 : A=D
    · rwa [h1] at he
    by_cases h2 : A=reverse D
    · rwa [h2,wiener_reverse] at he
    have := lose A ha h1 h2
    omega
  refine ⟨hminD,?_,?_⟩
  · intro A hA
    constructor
    · intro eq
      change wiener A = minimum G at eq
      by_contra! h
      have := lose A hA h.1 h.2
      omega
    · rintro (rfl|rfl)
      · exact hminD
      · exact (wiener_reverse D).trans hminD
  · intro A hA hne hr
    rw [← hminD]
    exact lose A hA hne hr

end Layers

open Routes

private theorem forcing_small {V : Type} [Fintype V] (H : SimpleGraph V) (F : Digraph V) (h : Orients H F)
    (he : ∃ x y, H.Adj x y) (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W)
      (e : SimpleGraph.Embedding H G) (D : Digraph W),
      vertexConnected G k ∧ G.diam = 2 ∧ G.chromaticNumber = H.chromaticNumber + 1 ∧
      Orients G D ∧ Orients G (reverse D) ∧ D ≠ reverse D ∧
      (∀ x y, D.Adj (e x) (e y) ↔ F.Adj x y) ∧
      (∀ x y, distance D (e x) (e y) = distance F x y) ∧
      (∀ A : Digraph W, Orients G A →
        (wiener A = minimum G ↔ A = D ∨ A = reverse D)) ∧
      (∀ A : Digraph W, Orients G A → A ≠ D → A ≠ reverse D →
        minimum G + b ≤ wiener A) := by
  obtain ⟨u,v,huv⟩ := he
  let q := H.chromaticNumber.toNat
  have hq : H.chromaticNumber = (q:ℕ∞) :=
    (ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
      ⟨_, H.colorable_of_fintype⟩)).symm
  obtain ⟨c⟩ : H.Colorable q := H.colorable_chromaticNumber_of_fintype
  have hq2 : 2 ≤ q := by
    by_contra! ht
    exact c.valid huv (Fin.ext (by omega))
  let E := {p : V × V // F.Adj p.1 p.2}
  let P : Plan V E := {
    tail := fun e => e.val.1
    head := fun e => e.val.2
    distinct := fun e => ((h.support _ _).mpr (.inl e.property)).ne
    color := fun x => (c x).val
    shortBase := false
  }
  have hc : chosen P F := by
    intro x y
    constructor
    · intro ha
      exact ⟨⟨(x,y),ha⟩,rfl,rfl⟩
    · rintro ⟨e,rfl,rfl⟩
      exact e.property
  obtain ⟨M,hM⟩ := choose_many P b
  let A := B P M F
  let X := expand P M F
  let r := rank P M
  have hA : Orients A X := orients_expand P M h h
  have hf : Layers.forward r X := forward_expand P M F
  have hx : ∀ U, Orients A U → Layers.forward r U → U ≠ X → excess X + b ≤ excess U := by
    intro U hU hr hn
    obtain ⟨D,hd,rfl⟩ := expand_of_forward P M h hU hr
    have hne : D ≠ F := by rintro rfl; exact hn rfl
    have hg := gap P M F D hc h hd
    have hv := Nat.mul_le_mul_right (M^2) (errors_pos P F D hc h hd hne)
    change 1 * M^2 ≤ errors P D * M^2 at hv
    rw [one_mul] at hv
    unfold X
    omega
  let N := excess X + b + k + 2
  have hp : 1 ≤ pCount P := by unfold pCount;split <;> omega
  have hN : 2 ≤ N := by unfold N;omega
  have hkN : k ≤ N := by unfold N;omega
  have ht : excess X + b ≤ 2*(N-1) := by unfold N;omega
  let W := Layers.Vertex (Vertex P M) (pCount P) N false
  let G := Layers.host A r N false
  let Y := Layers.extend r N false X
  let e : SimpleGraph.Embedding H G :=
    ⟨⟨fun x => Layers.base (old x), fun x y he => by simpa [Layers.base,old] using he⟩,
      fun {x y} => old_adj P M h x y⟩
  obtain ⟨hY,_,hkeep⟩ := Layers.extension_preserves hA hf N false
  have hcol : A.chromaticNumber = H.chromaticNumber :=
    chromatic P M h rfl hq hq2 (fun x => (c x).isLt) (fun _ _ a => fun eq => c.valid a (Fin.ext eq))
  have hbase : ∃ x y, A.Adj x y := ⟨old u,old v,(old_adj P M h u v).mpr huv⟩
  have hd : Y ≠ reverse Y := by
    intro he
    rcases (hY.support _ _).mp (e.map_adj_iff.mpr huv) with a|a
    · exact hY.asymmetric a (show (reverse Y).Adj (e u) (e v) by rw [← he];exact a)
    · exact hY.asymmetric a (show (reverse Y).Adj (e v) (e u) by rw [← he];exact a)
  obtain ⟨_,hw,hg⟩ := Layers.winners A r X hp (dropFirst:=false) (by simp) hN hb hA hf ht hx
  refine ⟨W,inferInstance,G,e,Y, Layers.host_vertexConnected A r hp hN hk hkN,
    Layers.host_diameter A r hp hN (top_neighbor P M (F:=F) rfl), ?_,
    hY,hY.reverse_dir,hd,old_arc P M F,?_,hw,hg⟩
  · rw [Layers.host_chromatic A r hp hN hbase,hcol]
  · intro x y
    exact (hkeep _ _).trans (old_distance P M F x y)

private theorem relabel_distance {V W : Type*} (e : W ≃ V) (F : Digraph V) (x y : W) :
    distance (⟨fun a b => F.Adj (e a) (e b)⟩ : Digraph W) x y = distance F (e x) (e y) := by
  unfold distance
  congr 1
  ext n
  change reachesIn (⟨fun a b => F.Adj (e a) (e b)⟩ : Digraph W) x y n ↔ reachesIn F (e x) (e y) n
  induction n generalizing x with
  | zero => exact e.injective.eq_iff.symm
  | succ n ih =>
    constructor
    · rintro ⟨z,ha,hr⟩
      exact ⟨e z,ha,(ih _).mp hr⟩
    · rintro ⟨z,ha,hr⟩
      obtain ⟨w,rfl⟩ := e.surjective z
      exact ⟨w,ha,(ih _).mpr hr⟩

variable {V : Type*} [Fintype V]

theorem forcing (H : SimpleGraph V) (F : Digraph V) (h : Orients H F)
    (he : ∃ x y, H.Adj x y) (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W)
      (e : SimpleGraph.Embedding H G) (D : Digraph W),
      vertexConnected G k ∧ G.diam = 2 ∧ G.chromaticNumber = H.chromaticNumber + 1 ∧
      Orients G D ∧ Orients G (reverse D) ∧ D ≠ reverse D ∧
      (∀ x y, D.Adj (e x) (e y) ↔ F.Adj x y) ∧
      (∀ x y, distance D (e x) (e y) = distance F x y) ∧
      (∀ A : Digraph W, Orients G A →
        (wiener A = minimum G ↔ A = D ∨ A = reverse D)) ∧
      (∀ A : Digraph W, Orients G A → A ≠ D → A ≠ reverse D →
        minimum G + b ≤ wiener A) := by
  let e := (Fintype.equivFin V).symm
  let J := SimpleGraph.comap e H
  let T : Digraph (Fin (Fintype.card V)) := ⟨fun a b => F.Adj (e a) (e b)⟩
  let iso := SimpleGraph.Iso.comap e H
  have ht : Orients J T := ⟨fun _ _ => h.support _ _, fun ha => h.asymmetric ha⟩
  have hed : ∃ x y, J.Adj x y := by
    obtain ⟨x,y,ha⟩ := he
    exact ⟨_,_,iso.symm.map_adj_iff.mpr ha⟩
  obtain ⟨W,inst,G,i,D,hk',hd,hc,ho,hro,hne,hdir,hdist,hmin,hgap⟩ :=
    forcing_small J T ht hed b k hb hk
  have hχ : J.chromaticNumber = H.chromaticNumber := SimpleGraph.chromaticNumber_congr iso
  refine ⟨W,inst,G,i.comp iso.symm.toEmbedding,D,hk',hd,hc.trans (by rw [hχ]),
    ho,hro,hne,?_,?_,hmin,hgap⟩
  · intro x y
    change D.Adj (i (e.symm x)) (i (e.symm y)) ↔ F.Adj x y
    rw [hdir]
    change F.Adj (e (e.symm x)) (e (e.symm y)) ↔ _
    simp only [Equiv.apply_symm_apply]
  · intro x y
    change distance D (i (e.symm x)) (i (e.symm y)) = distance F x y
    rw [hdist]
    exact (relabel_distance e F _ _).trans (by simp only [Equiv.apply_symm_apply])

end
end WienerOrientations
