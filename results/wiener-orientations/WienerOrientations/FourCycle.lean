module

public import WienerOrientations.Paths
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-! Section 5: the clockwise four-cycle and the four direction bits. -/
namespace WienerOrientations.Small

abbrev C4 := SimpleGraph.cycleGraph 4
abbrev Word := Fin 4 → Bool

theorem miniFourNeZero : NeZero (4 : ℕ) := ⟨Nat.succ_ne_zero 3⟩

def clock : Digraph (Fin 4) where
  Adj x y := Fin.add x (@Fin.ofNat 4 miniFourNeZero 1) = y

def directed (σ : Word) : Digraph (Fin 4) where
  Adj x y := (x+1=y ∧ σ x = true) ∨ (y+1=x ∧ σ y = false)

theorem clock_orients : Orients C4 clock := by
  constructor
  · change ∀ x y : Fin 4, C4.Adj x y ↔ x+1=y ∨ y+1=x
    decide +kernel
  · have h : ∀ x y : Fin 4, x+1=y → ¬y+1=x := by decide +kernel
    exact fun {x y} => h x y

theorem clock_cycle : ¬ acyclic clock := by
  intro h
  exact h 0 3 ⟨1,rfl,2,rfl,3,rfl,0,rfl,rfl⟩

theorem clock_two : C4.chromaticNumber = 2 := by
  apply le_antisymm
  · have hc : C4.Colorable 2 := by
      let c := fun x : Fin 4 => (⟨x.val%2,by omega⟩ : Fin 2)
      have hit : ∀ x y, C4.Adj x y → c x ≠ c y := by unfold c; decide +kernel
      exact ⟨SimpleGraph.Coloring.mk c (fun {x y} => hit x y)⟩
    simpa using hc.chromaticNumber_le
  · exact SimpleGraph.two_le_chromaticNumber_of_adj (show C4.Adj 0 1 by decide)

theorem clock_edge : ∃ x y, C4.Adj x y := by
  exact ⟨0,1,by decide⟩

theorem directed_orients (σ : Word) : Orients C4 (directed σ) := by
  constructor
  · intro x y
    rw [clock_orients.support]
    change (x+1=y ∨ y+1=x) ↔ _
    cases hx : σ x <;> cases hy : σ y <;> simp only [directed,hx,hy] <;> tauto
  · rintro x y (⟨h,hx⟩|⟨h,hy⟩) (⟨g,gy⟩|⟨g,gx⟩)
    · exact clock_orients.asymmetric (x:=x) (y:=y) h g
    · simp_all
    · simp_all
    · exact clock_orients.asymmetric (x:=y) (y:=x) h g

theorem all_words {D : Digraph (Fin 4)} (h : Orients C4 D) : ∃ σ, D = directed σ := by
  classical
  refine ⟨fun i => decide (D.Adj i (i+1)), Digraph.ext ?_⟩
  funext x y
  apply propext
  simp only [directed,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro a
    rcases (clock_orients.support x y).mp ((h.support x y).mpr (.inl a)) with b|b
    · exact .inl ⟨b,by rwa [show x+1 = y from b]⟩
    · exact .inr ⟨b,by rw [show y+1 = x from b]; exact h.asymmetric a⟩
  · rintro (⟨rfl,a⟩|⟨rfl,a⟩)
    · exact a
    · exact ((h.support _ _).mp ((clock_orients.support _ _).mpr (.inr rfl))).resolve_right a

theorem clock_ones : clock = directed (fun _ => true) := by
  apply Digraph.ext
  funext x y
  simp [clock,directed]
  rfl

end WienerOrientations.Small
