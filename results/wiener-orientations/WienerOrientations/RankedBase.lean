module

public import WienerOrientations.Routes
public import WienerOrientations.Layers
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-! Sections 3 and 5: layer positions and all forward orientations of B. -/
namespace WienerOrientations.Routes
noncomputable section
open scoped Classical

variable {V E : Type*} (P : Plan V E) (M : ℕ)
variable {H : SimpleGraph V} {F D : Digraph V}

def B (F : Digraph V) := (expand P M F).toSimpleGraphInclusive

theorem old_arc (D : Digraph V) (x y : V) :
    (expand P M D).Adj (old x) (old y) ↔ D.Adj x y := by
  constructor
  · intro h
    cases h with
    | internal h => exact h
  · exact Arc.internal

theorem old_adj (hF : Orients H F) (x y : V) :
    (B P M F).Adj (old x) (old y) ↔ H.Adj x y := by
  rw [B, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    old_arc, old_arc, ← hF.support]
  exact and_iff_right_of_imp fun h => by simpa [old] using h.ne

def old_embedding (hF : Orients H F) : SimpleGraph.Embedding H (B P M F) :=
  ⟨⟨old, by intro x y h; simpa [old] using h⟩, fun {x y} => old_adj P M hF x y⟩

variable [Fintype E]

def nL := Fintype.card {e // leftBend P e}
def nR := Fintype.card {e // rightBend P e}
def pCount := if P.shortBase then 10 else 10 + nL P + nR P

/-- Numbering starts at zero. Each private bend gets a dedicated position.
In the shorter base old vertices share the fourth chain vertex's layer. -/
def position : Vertex P M → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => if P.shortBase then 9 else 8 + nL P + nR P))
    (Sum.elim (fun _ => if P.shortBase then 4 else 7 + nL P)
      (Sum.elim (fun i => i.val+1)
        (Sum.elim (fun e => 7 + (Fintype.equivFin {e // leftBend P e} e).val)
          (Sum.elim (fun e => 8 + nL P + (Fintype.equivFin {e // rightBend P e} e).val)
            (fun _ => 9 + nL P + nR P)))))

set_option backward.proofsInPublic true in
omit [Fintype E] in
theorem normal_of_sink (i : Fin (sinkCount P)) : P.shortBase = false := by
  have := i.isLt
  unfold sinkCount at this
  split at this <;> simp_all

set_option backward.proofsInPublic true in
theorem before_sink (hs : P.shortBase = false)
    {x : Vertex P M} (hx : ∀ j, x ≠ sink j) :
    position P M x < 9 + nL P + nR P := by
  rcases x with (⟨e,i⟩|⟨e,i⟩)|x|i|l|r|j
  · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 8) (Nat.le_add_right .. |>.trans (Nat.le_add_right ..))
  · simp [position,hs]
  · simp only [position,hs,Bool.false_eq_true,ite_false]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (of_decide_eq_true rfl : 7 < 9) _) (Nat.le_add_right ..)
  · have hi := i.isLt
    simp [chain,hs] at hi
    exact (Nat.add_lt_add_right hi 1).trans_le ((of_decide_eq_true rfl : 7 ≤ 9).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  · exact (Nat.add_lt_add_left (Fintype.equivFin {e // leftBend P e} l).isLt 7).trans_le
      ((Nat.add_le_add_right (of_decide_eq_true rfl : 7 ≤ 9) _).trans (Nat.le_add_right ..))
  · exact (Nat.add_lt_add_left (Fintype.equivFin {e // rightBend P e} r).isLt (8+nL P))
      |>.trans_le (Nat.add_le_add_right (Nat.add_le_add_right (of_decide_eq_true rfl : 8 ≤ 9) _) _)
  · exact (hx j rfl).elim

set_option backward.proofsInPublic true in
theorem position_lt (x : Vertex P M) : position P M x < pCount P := by
  by_cases hs : P.shortBase = false
  · simp only [pCount,hs,Bool.false_eq_true,ite_false]
    by_cases hx : ∀ j, x ≠ sink j
    · exact (before_sink P M hs hx).trans (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_succ_self 9) _) _)
    push Not at hx
    obtain ⟨j,rfl⟩ := hx
    simp [position]
  · rcases x with (⟨e,i⟩|⟨e,i⟩)|x|i|l|r|j
    · simp [position,pCount,show P.shortBase = true by simpa using hs]
    · simp [position,pCount,show P.shortBase = true by simpa using hs]
    · simp [position,pCount,show P.shortBase = true by simpa using hs]
    · have ht : P.shortBase = true := by simpa using hs
      have hi := i.isLt
      simp [chain,ht] at hi
      simp only [position,pCount,ht]
      exact (Nat.add_lt_add_right hi 1).trans (Nat.lt_succ_self 9)
    · exact (hs l.property.1).elim
    · exact (hs r.property.1).elim
    · exact (hs (normal_of_sink P j)).elim

def rank (x : Vertex P M) : Fin (pCount P) := ⟨position P M x,position_lt P M x⟩

/-- Every arc not internal to H has strictly increasing rank and is present
independently of the orientation on H. This is the only schedule invariant
needed to recover an arbitrary forward orientation by restriction. -/
private theorem classify (D : Digraph V) {x y : Vertex P M}
    (a : (expand P M D).Adj x y) :
    (∃ u v, x = old u ∧ y = old v ∧ D.Adj u v) ∨
    (rank P M x < rank P M y ∧ ∀ T : Digraph V, (expand P M T).Adj x y) := by
  simp only [rank, Fin.mk_lt_mk]
  cases a with
  | internal h => exact .inl ⟨_,_,rfl,rfl,h⟩
  | cross i j h => exact .inr ⟨by simp only [position, Sum.elim_inl, Sum.elim_inr]; split <;> omega, fun _ => .cross i j h⟩
  | enter i h => exact .inr ⟨by simp only [position, Sum.elim_inl, Sum.elim_inr]; split <;> omega,fun _ => .enter i h⟩
  | enterB e i => exact .inr ⟨by simp only [position, Sum.elim_inl, Sum.elim_inr]; omega,fun _ => .enterB e i⟩
  | enterH e =>
    refine .inr ⟨?_,fun _ => .enterH e⟩
    simp [position, e.property.1, nL]
  | leave i h => exact .inr ⟨by simp only [position, Sum.elim_inl, Sum.elim_inr]; split <;> omega,fun _ => .leave i h⟩
  | leaveH e =>
    refine .inr ⟨?_,fun _ => .leaveH e⟩
    simp [position, e.property.1]
    omega
  | leaveB e i =>
    refine .inr ⟨?_,fun _ => .leaveB e i⟩
    simp [position, e.property.1, nR]
  | start e i => exact .inr ⟨by simp [position,first],fun _ => .start e i⟩
  | next h => exact .inr ⟨by simp only [position, Sum.elim_inl, Sum.elim_inr]; omega,fun _ => .next h⟩
  | finish e i =>
    refine .inr ⟨?_,fun _ => .finish e i⟩
    change chain P - 1 + 1 < (if P.shortBase then 9 else 8 + nL P + nR P)
    by_cases hs : P.shortBase <;> simp [chain,hs] <;> omega
  | final i hx h =>
    exact .inr ⟨before_sink P M (normal_of_sink P i) hx,fun _ => .final i hx h⟩

theorem forward_expand (D : Digraph V) :
    Layers.forward (rank P M) (expand P M D) := by
  intro x y h
  rcases classify P M D h with ⟨u,v,rfl,rfl,_⟩|⟨h,_⟩
  · exact le_rfl
  · exact h.le

private theorem transfer (hF : Orients H F) (hD : Orients H D) {x y : Vertex P M}
    (a : (expand P M D).Adj x y) :
    (expand P M F).Adj x y ∨ (expand P M F).Adj y x := by
  rcases classify P M D a with ⟨u,v,rfl,rfl,h⟩|⟨_,h⟩
  · rw [old_arc,old_arc,← hF.support]
    exact (hD.support _ _).mpr (.inl h)
  · exact .inl (h F)

theorem orients_expand (hF : Orients H F) (hD : Orients H D) :
    Orients (B P M F) (expand P M D) := by
  have asym : ∀ {x y}, (expand P M D).Adj x y → ¬(expand P M D).Adj y x := by
    intro x y a b
    rcases classify P M D a with ⟨u,v,rfl,rfl,h⟩|⟨h,_⟩
    · exact hD.asymmetric h ((old_arc P M D v u).mp b)
    · exact h.not_ge (forward_expand P M D b)
  refine ⟨?_,asym⟩
  intro x y
  rw [B,Digraph.toSimpleGraphInclusive,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,a|a⟩
    · exact transfer P M hD hF a
    · exact (transfer P M hD hF a).symm
  · rintro (a|a)
    · exact ⟨fun h => by subst y; exact asym a a,transfer P M hF hD a⟩
    · exact ⟨fun h => by subst y; exact asym a a,(transfer P M hF hD a).symm⟩

theorem expand_of_forward (hF : Orients H F) {U : Digraph (Vertex P M)}
    (hU : Orients (B P M F) U) (hfw : Layers.forward (rank P M) U) :
    ∃ D, Orients H D ∧ U = expand P M D := by
  let D : Digraph V := ⟨fun x y => U.Adj (old x) (old y)⟩
  have hD : Orients H D :=
    ⟨fun x y => (old_adj P M hF x y).symm.trans (hU.support _ _), fun a => hU.asymmetric a⟩
  refine ⟨D,hD,?_⟩
  have hE := orients_expand P M hF hD
  have inc : ∀ {x y}, (expand P M D).Adj x y → U.Adj x y := by
    intro x y a
    rcases classify P M D a with ⟨u,v,rfl,rfl,h⟩|⟨h,_⟩
    · exact h
    · exact ((hU.support x y).mp ((hE.support x y).mpr (.inl a))).resolve_right
        (fun b => h.not_ge (hfw b))
  apply Digraph.ext
  funext x y
  apply propext
  refine ⟨fun a => ?_,inc⟩
  exact ((hE.support x y).mp ((hU.support x y).mpr (.inl a))).resolve_right
    (fun b => hU.asymmetric a (inc b))

omit [Fintype E] in
/-- The final pair are both above any missed layer. One of them has a
color different from x, even if the coloring of the old graph is arbitrary. -/
private theorem choose_sink (hshort : P.shortBase = false) (x : Vertex P M) :
    ∃ j : Fin (sinkCount P), hue x ≠ j.val := by
  have ht : sinkCount P = 2 := by simp [sinkCount,hshort]
  by_cases h : hue x = 0
  · exact ⟨⟨1,by omega⟩,by simp [h]⟩
  · exact ⟨⟨0,by omega⟩,h⟩

theorem top_neighbor (hshort : P.shortBase = false) :
    ∀ x i, rank P M x < i → ∃ y, i ≤ rank P M y ∧ (B P M F).Adj x y := by
  intro x i h
  have last_le (j : Fin (sinkCount P)) : i ≤ rank P M (sink j) := by
    have hi := i.isLt
    have hp : pCount P = 10 + nL P + nR P := by simp [pCount,hshort]
    change i.val ≤ 9 + nL P + nR P
    omega
  have hn : ∀ j, x ≠ sink j := by
    rintro j rfl
    exact h.not_ge (last_le j)
  obtain ⟨j,hj⟩ := choose_sink P M hshort x
  exact ⟨sink j,last_le j,hn j,.inl (.final j hn hj)⟩

omit [Fintype E] in
private theorem proper (hF : Orients H F) (hshort : P.shortBase = false)
    (hvalid : ∀ ⦃x y⦄, H.Adj x y → P.color x ≠ P.color y)
    {x y : Vertex P M} (a : (expand P M F).Adj x y) : hue x ≠ hue y := by
  cases a with
  | internal h => exact hvalid ((hF.support _ _).mpr (.inl h))
  | cross _ _ _ => exact Nat.zero_ne_one
  | enter i h => exact (fun he => h ⟨hshort,he.symm⟩)
  | enterB e i => exact Nat.zero_ne_one
  | enterH e => simp [hue,e.property.2]
  | leave i h => exact fun he => h ⟨hshort,he⟩
  | leaveH e => simp [hue,e.property.2]
  | leaveB e i => exact Nat.zero_ne_one
  | start _ _ => simp [hue,first]
  | next h => simp only [hue]; omega
  | finish _ _ => simp [hue,last,chain,hshort]
  | final _ _ h => exact h

omit [Fintype E] in
theorem chromatic (hF : Orients H F) (hshort : P.shortBase = false)
    {q : ℕ} (hq : H.chromaticNumber = (q : ℕ∞)) (hq2 : 2 ≤ q)
    (hc : ∀ x, P.color x < q)
    (hvalid : ∀ ⦃x y⦄, H.Adj x y → P.color x ≠ P.color y) :
    (B P M F).chromaticNumber = H.chromaticNumber := by
  apply le_antisymm
  · rw [hq,SimpleGraph.chromaticNumber_le_iff_colorable]
    have bound (x : Vertex P M) : hue x < q := by
      have ht : sinkCount P = 2 := by simp [sinkCount,hshort]
      rcases x with (⟨e,i⟩|⟨e,i⟩)|x|i|l|r|j <;> simp only [hue] <;>
        first | exact hc _ | omega
    refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨hue x,bound x⟩) ?_⟩
    rintro x y ⟨_,a|a⟩ eq
    · exact proper P M hF hshort hvalid a (congrArg Fin.val eq)
    · exact proper P M hF hshort hvalid a (congrArg Fin.val eq.symm)
  · exact SimpleGraph.chromaticNumber_mono_of_hom (old_embedding P M hF).toHom

end
end WienerOrientations.Routes
