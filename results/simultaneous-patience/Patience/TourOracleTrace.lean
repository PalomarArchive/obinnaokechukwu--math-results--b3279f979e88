module
public import Patience.TourOracle

/-! # Nonadaptive oracle transcript for a whole payoff
A payoff entry has a precomputed list of at most three sign queries. Two are
needed for a main transition; at most one further sign query is needed for
the outside selector. No list contains an equilibrium-dependent choice. -/
@[expose] public section
namespace Patience.TourOracle
open Tour TourBorder

abbrev Address := ℕ × ℕ
def firstReads {k p : ℕ} : Padded k p → List Address
  | .inl (.inl x) => [(x.1,targetColumn x.2 (firstTarget x.2))]
  | _ => []

def mainReads {k : ℕ} (x y : Fin (k+1) × Fin (k+1)) : List Address :=
  if x.2=y.2 then [] else match successorTarget (k+1) y.2 x.2 with
    | none => []
    | some n => [(x.1,targetColumn x.2 n),(y.1,targetColumn y.2 x.2)]

def padReads {k p : ℕ} : Padded k p → Padded k p → List Address
  | .inl (.inl x),.inl (.inl y) => mainReads x y
  | _,_ => []

def coreReads {k p : ℕ} : Aux (Padded k p) → Aux (Padded k p) → List Address
  | .inr (.inl i),.inr (.inl j) => padReads i j
  | .inr (.inl i),.inr (.inr _) => firstReads i
  | _,_ => []

def rowReads {k p : ℕ} : TourAction k p → List Address
  | some (.inr (.inl i)) => firstReads i
  | _ => []

def bodyReads {k p : ℕ} : TourAction k p → TourAction k p → List Address
  | some i,some j => coreReads i j
  | _,_ => []

def trace {k p : ℕ} (x y : TourAction k p) := rowReads x ++ bodyReads x y

def Agree (B C : Oracle) (L : List Address) := ∀ a ∈ L, B a.1 a.2 = C a.1 a.2

theorem firstReads_ok {k p : ℕ} (B C : Oracle) (i : Padded k p) (h : Agree B C (firstReads i)) :
    firstBit B i = firstBit C i := by
  rcases i with (x|g)|a
  · exact h (x.1,targetColumn x.2 (firstTarget x.2)) (by simp [firstReads])
  · rfl
  · rfl

theorem mainReads_ok {k : ℕ} (B C : Oracle) (q : ℕ) (x y : Fin (k+1) × Fin (k+1))
    (h : Agree B C (mainReads x y)) : mainEntry B q x y = mainEntry C q x y := by
  by_cases he : x.2=y.2
  · simp [mainEntry,he]
  · cases hn : successorTarget (k+1) y.2 x.2 with
    | none => simp [mainEntry,he,hn]
    | some n =>
      have hx := h (x.1,targetColumn x.2 n) (by simp [mainReads,he,hn])
      have hy := h (y.1,targetColumn y.2 x.2) (by simp [mainReads,he,hn])
      simp only [mainEntry,ite_eq_right he,hn]; rw [show B x.1 _ = C x.1 _ from hx,show B y.1 _ = C y.1 _ from hy]

theorem padReads_ok {k p : ℕ} (B C : Oracle) (q : ℕ) (i j : Padded k p)
    (h : Agree B C (padReads i j)) : paddedEntry B q i j = paddedEntry C q i j := by
  rcases i with (x|g)|a <;> rcases j with (y|f)|b <;> first | rfl | exact mainReads_ok _ _ _ _ _ h

theorem coreReads_ok {k p : ℕ} (B C : Oracle) (q : ℕ) (i j : Aux (Padded k p))
    (h : Agree B C (coreReads i j)) : coreEntry B q i j = coreEntry C q i j := by
  rcases i with a|(x|a) <;> rcases j with b|(y|b) <;> first | rfl | exact padReads_ok _ _ _ _ _ h |
    exact congrArg bitNat (firstReads_ok B C _ h)

theorem rowReads_ok {k p : ℕ} (B C : Oracle) (i : TourAction k p) (h : Agree B C (rowReads i)) :
    signedBit (firstBit B) i = signedBit (firstBit C) i := by
  rcases i with _|a
  · rfl
  · rcases a with a|(x|a) <;> first | rfl | exact congrArg Bool.not (firstReads_ok _ _ _ h)

/-- The list completely determines the actual integer payoff, for *every*
Boolean sign oracle, not merely for Hadamard inputs. -/
theorem trace_suffices {k p : ℕ} (B C : Oracle) (q : ℕ) (x y : TourAction k p)
    (h : Agree B C (trace x y)) : entry B q x y = entry C q x y := by
  have hr := rowReads_ok B C x (fun a ha => h a (List.mem_append_left _ ha))
  have hb : inside B q x y = inside C q x y := by
    rcases x with _|x <;> rcases y with _|y <;> first | rfl |
      exact coreReads_ok _ _ _ _ _ (fun a ha => h a (List.mem_append_right _ ha))
  simp [entry,hr,hb]

theorem trace_length {k p : ℕ} (x y : TourAction k p) : (trace x y).length ≤ 3 := by
  have hfirst (i : Padded k p) : (firstReads i).length ≤ 1 := by
    rcases i with (u|u)|u <;> simp [firstReads]
  have hmain (i j : Fin (k+1) × Fin (k+1)) : (mainReads i j).length ≤ 2 := by
    unfold mainReads; split
    · decide
    · split <;> simp
  have hpad (i j : Padded k p) : (padReads i j).length ≤ 2 := by
    rcases i with (u|u)|u <;> rcases j with (v|v)|v <;> first | exact hmain _ _ | exact Nat.zero_le _
  have hcore (i j : Aux (Padded k p)) : (coreReads i j).length ≤ 2 := by
    rcases i with u|(u|u) <;> rcases j with v|(v|v) <;> first | exact hpad _ _ | exact (hfirst _).trans (by decide) | exact Nat.zero_le _
  have hb : (bodyReads x y).length ≤ 2 := by
    rcases x with _|x <;> rcases y with _|y <;> first | exact hcore _ _ | exact Nat.zero_le _
  have hr : (rowReads x).length ≤ 1 := by
    rcases x with _|u
    · exact Nat.zero_le _
    · rcases u with u|(u|u) <;> first | exact hfirst _ | exact Nat.zero_le _
  simp only [trace,List.length_append]
  omega

end Patience.TourOracle
