module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Equiv.Defs

/-! # Explicit Euler traversal
Arrows are placed in stages centred at each nonzero vertex. The stage and offset
are computed directly from an ordered pair. The inverse map reads the arrow
without enumerating earlier stages. -/

@[expose] public section
namespace Patience.Tour

/-- Stage `a` visits all vertices above `a` in order. -/
def admissiblePhase (r a t : ℕ) : Prop := 0 < a ∧ a < r ∧ t < 2 * (r - a)

/-- The nonloop arrows of the complete directed graph. -/
def admissibleArrow (r i j : ℕ) : Prop := i < r ∧ j < r ∧ i ≠ j

/-- The arrow at local offset `t` of stage `a`. -/
def arrow (r a t : ℕ) : ℕ × ℕ :=
  if t = 0 then (0, a)
  else if t+1 = 2*(r-a) then (a, 0)
  else if t%2 = 1 then (a, a+(t+1)/2)
  else (a+t/2, a)

/-- The inverse stage/offset map, including the arrows incident to zero. -/
def phase (r i j : ℕ) : ℕ × ℕ :=
  if i = 0 then (j, 0)
  else if j = 0 then (i, 2*(r-i)-1)
  else if i < j then (i, 2*(j-i)-1)
  else (j, 2*(i-j))

theorem arrow_admissible {r a t : ℕ} (h : admissiblePhase r a t) :
    admissibleArrow r (arrow r a t).1 (arrow r a t).2 := by
  obtain ⟨ha, har, ht⟩ := h
  unfold arrow admissibleArrow
  split_ifs <;> simp <;> omega

theorem phase_admissible {r i j : ℕ} (h : admissibleArrow r i j) :
    admissiblePhase r (phase r i j).1 (phase r i j).2 := by
  obtain ⟨hi, hj, hij⟩ := h
  unfold phase admissiblePhase
  split_ifs <;> simp <;> omega

theorem arrow_phase {r i j : ℕ} (h : admissibleArrow r i j) :
    arrow r (phase r i j).1 (phase r i j).2 = (i,j) := by
  obtain ⟨hi, hj, hij⟩ := h
  unfold phase
  split_ifs <;> simp only [arrow] <;>
    split_ifs <;> simp only [Prod.mk.injEq, and_true, true_and] <;> omega

theorem phase_arrow {r a t : ℕ} (h : admissiblePhase r a t) :
    phase r (arrow r a t).1 (arrow r a t).2 = (a,t) := by
  obtain ⟨ha, har, ht⟩ := h
  unfold arrow
  split_ifs <;> simp only [phase] <;>
    split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- Every nonloop directed edge occurs exactly once. -/
def phaseEquivArrows (r : ℕ) :
    {p : ℕ × ℕ // admissiblePhase r p.1 p.2} ≃
      {e : ℕ × ℕ // admissibleArrow r e.1 e.2} where
  toFun p := ⟨_, arrow_admissible p.2⟩
  invFun e := ⟨_, phase_admissible e.2⟩
  left_inv p := Subtype.ext (phase_arrow p.2)
  right_inv e := Subtype.ext (arrow_phase e.2)

/-- Increment a vertex, returning to zero at the top end. -/
def wrap (r v : ℕ) : ℕ := if v+1 = r then 0 else v+1

/-- Next arrow's destination; the edge closing the walk has no successor
in the truncated list used to construct the matrix. -/
def successorTarget (r i j : ℕ) : Option ℕ :=
  if i=0 then some (wrap r j)
  else if j=0 then (if i+1=r then none else some (i+1))
  else if i<j then some i else some (wrap r i)

/-- The next phase, advancing to the next central vertex at each stage boundary. -/
def advance (r a t : ℕ) : Option (ℕ × ℕ) :=
  if t+1 < 2*(r-a) then some (a,t+1)
  else if a+1 < r then some (a+1,0) else none

theorem successor_correct {r i j : ℕ} (h : admissibleArrow r i j) :
    advance r (phase r i j).1 (phase r i j).2 =
      (successorTarget r i j).map (fun k => phase r j k) := by
  obtain ⟨hi,hj,hij⟩ := h
  unfold successorTarget
  split_ifs <;> simp only [Option.map_some, Option.map_none, wrap] <;>
    (try split_ifs) <;> unfold phase <;> split_ifs <;> dsimp <;>
    unfold advance <;> split_ifs <;> simp_all <;> omega

end Patience.Tour
