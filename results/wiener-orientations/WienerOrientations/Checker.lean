module

public import WienerOrientations.Verification
public import WienerOrientations.Word

@[expose] public section

/-! Corollary 6.2, membership in the word model. The syntax depends on the
fixed girth cutoff only. Every graph-dependent read, comparison, quantifier
and addition belongs to the machine language, including the girth test. -/
namespace WienerOrientations.Word.Checker
open Verification Expr
set_option autoImplicit false

variable {n : ℕ}

def matrix (f : Fin n → Fin n → ℕ) (i j : ℕ) : ℕ :=
  if hi : i < n then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Threshold, adjacency matrix, color column, arc matrix, level matrix.
All unused locations in the four finite banks read as zero. -/
def input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (c : Certificate (Fin n)) : Mem
  | 0, _, _ => t
  | 1, i, j => matrix (fun x y => if G.Adj x y then 1 else 0) i j
  | 2, i, j => if hi : i < n then if j = 0 then (c.color ⟨i, hi⟩).val else 0 else 0
  | 3, i, j => matrix (fun x y => if c.arcs x y then 1 else 0) i j
  | 4, i, j => matrix (fun x y => (c.d x y).val) i j
  | _+5, _, _ => 0

def neg (e : Expr) : Expr := op .imp e (lit 0)

def edges : Expr :=
  let x := reg 1
  let y := reg 0
  let adj := get 1 x y
  let xy := get 3 x y
  let yx := get 3 y x
  loop .all (loop .all
    (op .conj (op .equiv adj (op .disj xy yx))
      (op .conj (op .imp xy (neg yx))
        (op .imp adj (neg (op .eq (get 2 x (lit 0)) (get 2 y (lit 0))))))))

/-- The innermost triple is x,y,z in slots 2,1,0. In the two-loop
guard, x,y are still in slots 1,0 before the witness loop pushes z. -/
def levels : Expr :=
  let x := reg 2
  let y := reg 1
  let z := reg 0
  let xz := get 3 x z
  let dxy := get 4 x y
  let dz := op .add (get 4 z y) (lit 1)
  op .conj (loop .all (op .eq (get 4 z z) (lit 0)))
    (op .conj
      (loop .all (loop .all (loop .all (op .disj (neg xz) (op .le dxy dz)))))
      (loop .all (loop .all
        (op .disj (op .disj (op .eq y z) (op .le len (get 4 y z)))
          (loop .any (op .conj xz (op .eq dxy dz)))))))

/-- The sentinel contributes zero, even in an arbitrary untrusted table. -/
def score : Expr :=
  let d := get 4 (reg 1) (reg 0)
  op .le (loop .sum (loop .sum (op .mul d (op .lt d len)))) (get 0 (lit 0) (lit 0))

/-- Expand a conjunction at compile time over finitely many constants. -/
def fixed (k : ℕ) (f : Fin k → Expr) : Expr :=
  (List.finRange k).foldr (fun i e => op .conj (f i) e) (lit 1)

/-- Build k nested loops; the most recently chosen vertex occupies slot 0. -/
def bindAll : ℕ → Expr → Expr
  | 0, e => e
  | k+1, e => bindAll k (loop .all e)

/-- Only adjacency on the fixed k-cycle is evaluated at compile time.
The host adjacency is always read at run time from bank 1. -/
def cycleAt (k : ℕ) : Expr :=
  if k ≤ 2 then lit 1 else
    bindAll k (neg (fixed k fun i => fixed k fun j =>
      op .conj
        (op .imp (op .eq (reg i.val) (reg j.val))
          (if i = j then lit 1 else lit 0))
        (if (SimpleGraph.cycleGraph k).Adj i j then get 1 (reg i.val) (reg j.val)
           else lit 1)))

def program (g : ℕ) : Expr :=
  op .conj (op .conj edges (fixed g fun k => cycleAt k.val))
    (op .conj levels score)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
  (c : Certificate (Fin n))

private theorem read {f : Fin n → Fin n → ℕ} (i j : Fin n) :
    matrix f i.val j.val = f i j := by
  simp [matrix]

private theorem read_bound {K : ℕ} (f : Fin n → Fin n → ℕ) (h : ∀ x y, f x y ≤ K)
    (i j : ℕ) : matrix f i j ≤ K := by
  unfold matrix
  split
  · split
    · exact h _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem check_edges (r : Regs) :
    eval n (input G t c) r edges = 1 ↔ (validEdges G c).passed = true := by
  simp only [edges, neg, eval, Fold.apply, Bin.apply, push, input, read,
    validEdges, both, every, test, Bool.and_eq_true, decide_eq_true_eq,
    ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  simp [Fin.ext_iff]

private theorem check_levels (r : Regs) :
    eval n (input G t c) r levels = 1 ↔ (bfs c).passed = true := by
  simp only [levels, neg, eval, Fold.apply, Bin.apply, push, input, read,
    bfs, both, either, every, someOne, test, Fin.ext_iff, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, ite_eq_left_iff, zero_ne_one, imp_false,
    not_not, Bool.not_eq_true, Fintype.card_fin]
  simp
  intro _ _
  refine forall_congr' fun i => forall_congr' fun j => ?_
  by_cases h : i.val = j.val <;> simp [h]

private theorem check_score (r : Regs) :
    eval n (input G t c) r score = 1 ↔ value c.d ≤ t := by
  simp [score, eval, Fold.apply, Bin.apply, push, input, read, value, mul_ite]

private theorem check_fixed {k : ℕ} (f : Fin k → Expr) (M : Mem) (r : Regs) :
    eval n M r (fixed k f) = 1 ↔ ∀ i, eval n M r (f i) = 1 := by
  suffices h : ∀ l : List (Fin k),
      eval n M r (l.foldr (fun i e => op .conj (f i) e) (lit 1)) = 1 ↔
        ∀ i ∈ l, eval n M r (f i) = 1 by
    simpa [fixed] using h (List.finRange k)
  intro l
  induction l with
  | nil => simp [eval]
  | cons i l ih => simp [eval, Bin.apply, ih]

private def bind : {k : ℕ} → (Fin k → Fin n) → Regs → Regs
  | 0, _, r => r
  | k+1, f, r => push (f 0).val (bind (fun i : Fin k => f i.succ) r)

private theorem bind_get {k : ℕ} (f : Fin k → Fin n) (r : Regs) (i : Fin k) :
    bind f r i.val = (f i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun i : Fin k => f i.succ) j

private theorem check_bind (k : ℕ) (e : Expr) (M : Mem) (r : Regs) :
    eval n M r (bindAll k e) = 1 ↔ ∀ f : Fin k → Fin n, eval n M (bind f r) e = 1 := by
  induction k generalizing e with
  | zero =>
    rw [bindAll]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [bindAll, ih]
    simp only [eval, Fold.apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    constructor
    · exact fun h f => h (fun j => f j.succ) (f 0)
    · intro h f i
      have ht := h (Fin.cons i f)
      simpa [bind, Fin.cons_succ] using ht

private theorem check_cycle (k : ℕ) (r : Regs) :
    eval n (input G t c) r (cycleAt k) = 1 ↔
      ∀ f : Fin k → Fin n, k ≤ 2 ∨ ¬∀ i j, (f i = f j → i = j) ∧
        ((SimpleGraph.cycleGraph k).Adj i j → G.Adj (f i) (f j)) := by
  by_cases hk : k ≤ 2
  · simp [cycleAt, hk, eval]
  simp only [cycleAt, hk, ↓reduceIte, check_bind, neg, eval, Bin.apply,
    ite_eq_left_iff, zero_ne_one, imp_false, not_not, check_fixed]
  simp only [apply_ite (eval n (input G t c) _), eval, bind_get, input, read,
    ite_eq_left_iff, zero_ne_one, imp_false, not_not, Fin.ext_iff, false_or, ite_eq_right_iff]

private theorem check_girth (g : ℕ) (r : Regs) :
    eval n (input G t c) r (fixed g fun k => cycleAt k.val) = 1 ↔
      (Verification.girth G g).passed = true := by
  rw [check_fixed]
  simp only [check_cycle]
  simp only [Verification.girth, every, both, either, test, negate, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
  simp [imp_iff_not_or]

theorem fits_input : Fits (input G t c) (fun _ => 0) (n+t+2) := by
  refine ⟨?_, fun i => Nat.zero_le _⟩
  intro b i j
  match b with
  | 0 => simp [input]; omega
  | 1 =>
    rw [input]
    apply read_bound
    intro x y
    split <;> omega
  | 2 =>
    rw [input]
    split
    · split <;> omega
    · omega
  | 3 =>
    rw [input]
    apply read_bound
    intro x y
    split <;> omega
  | 4 =>
    rw [input]
    apply read_bound
    intro x y
    have h := (c.d x y).isLt
    have := Fintype.card_fin n
    omega
  | _+5 => exact Nat.zero_le _

theorem eval_program (g : ℕ) :
    eval n (input G t c) (fun _ => 0) (program g) = 1 ↔
      (verify G g t c).passed = true := by
  simp [program, eval, Bin.apply, check_edges, check_girth, check_levels, check_score,
    verify, both, and_assoc]

theorem recognized (g : ℕ) :
    (∃ c, eval n (input G t c) (fun _ => 0) (program g) = 1) ↔
      G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧ minimum G ≤ t := by
  simp only [eval_program, Verification.result]

/-- Thus even an oversized binary threshold can be clipped before the
bounded-word program starts; this is sound for each candidate separately. -/
theorem value_bound (d : Levels (Fin n)) : value d ≤ n^3 := by
  calc
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, n := by
      unfold value
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      split
      · next h =>
          have := Fintype.card_fin n
          omega
      · exact Nat.zero_le _
    _ = n^3 := by simp; ring

theorem clip (g : ℕ) :
    eval n (input G (min t (n^3)) c) (fun _ => 0) (program g) = 1 ↔
      eval n (input G t c) (fun _ => 0) (program g) = 1 := by
  simp only [eval_program, Verification.pass, le_min_iff, value_bound, and_true]

theorem recognized_clip (g : ℕ) :
    (∃ c, eval n (input G (min t (n^3)) c) (fun _ => 0) (program g) = 1) ↔
      G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧ minimum G ≤ t := by
  simp only [clip, recognized]

end WienerOrientations.Word.Checker
