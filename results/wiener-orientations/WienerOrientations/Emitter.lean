module

public import WienerOrientations.Encoding
public import WienerOrientations.Word

@[expose] public section

/-! Corollary 6.2: a uniform emitter for the reduction. For each fixed
path length, one program per output quantity handles every graph order
and every valid numbered edge list. The graph itself is never queried. -/
namespace WienerOrientations.Word.Emitter
open Encoding
set_option autoImplicit false
variable {n m s : ℕ} {H : SimpleGraph (Fin n)}

def input (e : EdgeNames H (Fin m)) (k : Fin (m+1)) : Mem
  | 0, _, _ => n
  | 1, _, _ => k.val
  | 2, i, _ => if h : i < m then (e.left ⟨i,h⟩).val else 0
  | 3, i, _ => if h : i < m then (e.right ⟨i,h⟩).val else 0
  | _, _, _ => 0

def registers (x y : ℕ) : Regs := push x (push y (fun _ => 0))

def sizeCode (s : ℕ) : Expr :=
  .op .add (.get 0 (.lit 0) (.lit 0)) (.op .mul .len (.lit (s-1)))

def thresholdCode (s : ℕ) : Expr :=
  .op .add (.op .mul (.lit s) .len)
    (.op .mul (.lit 2) (.op .sub .len (.get 1 (.lit 0) (.lit 0))))

/-- Register 0 is the edge number bound by the loop. The tests here
are static because both s and i are parameters of the unrolled body. -/
def pointCode (s i : ℕ) : Expr :=
  if i = 0 then .get 2 (.reg 0) (.lit 0)
  else if i < s then
    .op .add (.get 0 (.lit 0) (.lit 0))
      (.op .add (.op .mul (.reg 0) (.lit (s-1))) (.lit (i-1)))
  else .get 3 (.reg 0) (.lit 0)

def matchCode (s i u v : ℕ) : Expr :=
  .op .conj (.op .eq (pointCode s i) (.reg u))
    (.op .eq (pointCode s (i+1)) (.reg v))

def rowCode (s i : ℕ) : Expr :=
  .op .disj (matchCode s i 1 2) (matchCode s i 2 1)

def anyRows (s : ℕ) : ℕ → Expr
  | 0 => .lit 0
  | j+1 => .op .disj (anyRows s j) (rowCode s j)

/-- A symmetric matrix cell, with the diagonal removed explicitly. -/
def adjacencyCode (s : ℕ) : Expr :=
  .op .conj (.op .eq (.op .eq (.reg 0) (.reg 1)) (.lit 0))
    (.loop .any (anyRows s s))

variable (e : EdgeNames H (Fin m)) (k : Fin (m+1))

theorem size_eval (s : ℕ) :
    eval m (input e k) (registers 0 0) (sizeCode s) = size n m s := by
  rfl

theorem threshold_eval (s : ℕ) :
    eval m (input e k) (registers 0 0) (thresholdCode s) = target s k := by
  rfl

private theorem input_bound (b i j : ℕ) : input e k b i j ≤ n + m := by
  unfold input
  split <;> first | omega | split <;> omega

theorem fits_zero (s : ℕ) : Fits (input e k) (registers 0 0) (n+m+size n m s+2) := by
  constructor
  · intro b i j
    have := input_bound e k b i j
    omega
  · rintro (_|_|i) <;> simp [registers,push]

theorem fits (x y : Vertex n m s) :
    Fits (input e k) (registers x.val y.val) (n+m+size n m s+2) := by
  constructor
  · intro b i j
    have := input_bound e k b i j
    omega
  · rintro (_|_|i) <;> simp only [registers,push] <;> omega

private theorem point_eval (r : Regs) (a : Fin m) (s i : ℕ) :
    eval m (input e k) (push a.val r) (pointCode s i) = (point e s a i).val := by
  by_cases hi : i = 0
  · simp [pointCode, point, hi, eval, input, push, old]
  by_cases h : i < s
  · simp [pointCode, point, hi, h, eval, input, push, slot, Bin.apply]
  · simp [pointCode, point, hi, h, eval, input, push, old]

private theorem row_eval (a : Fin m) (x y : Vertex n m s) (i : ℕ) :
    eval m (input e k) (push a.val (registers x.val y.val)) (rowCode s i) = 1 ↔
      s(point e s a i, point e s a (i+1)) = s(x,y) := by
  simp only [rowCode,matchCode,eval,Bin.apply,point_eval,registers,push,
    ite_eq_left_iff,zero_ne_one,imp_false,not_not,Fin.val_inj,Sym2.eq_iff]

private theorem rows_eval (a : Fin m) (x y : Vertex n m s) (j : ℕ) :
    eval m (input e k) (push a.val (registers x.val y.val)) (anyRows s j) = 1 ↔
      ∃ i < j, s(point e s a i, point e s a (i+1)) = s(x,y) := by
  induction j with
  | zero => simp [anyRows,eval]
  | succ j ih =>
    rw [Nat.exists_lt_succ_right]
    simp only [anyRows,eval,Bin.apply,ite_eq_left_iff,zero_ne_one,imp_false,not_not,ih,row_eval]

theorem adjacency_eval (x y : Vertex n m s) :
    eval m (input e k) (registers x.val y.val) (adjacencyCode s) = 1 ↔
      (readGraph (emit e s)).Adj x y := by
  have hxy : eval m (input e k) (registers x.val y.val)
      (.op .eq (.op .eq (.reg 0) (.reg 1)) (.lit 0)) = 1 ↔ x ≠ y := by
    simp only [eval,Bin.apply,registers,push,ite_eq_left_iff,ite_eq_right_iff,
      zero_ne_one,one_ne_zero,imp_false,not_not,Fin.val_inj,ne_eq]
  have hloop : eval m (input e k) (registers x.val y.val)
      (.loop .any (anyRows s s)) = 1 ↔
      ∃ a : Fin m, ∃ i < s, s(point e s a i, point e s a (i+1)) = s(x,y) := by
    rw [eval,Fold.apply]
    simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not,rows_eval]
  rw [adjacencyCode,eval,Bin.apply]
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not,hxy,hloop]
  rw [readGraph,SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, a, i, hi, he⟩
    exact ⟨⟨_, (mem_emit e s _).mpr ⟨a,i,hi,rfl⟩, he⟩,h⟩
  · rintro ⟨⟨r,hr,he⟩,h⟩
    obtain ⟨a,i,hi,rfl⟩ := (mem_emit e s r).mp hr
    exact ⟨h,a,i,hi,he⟩

theorem adjacency_bit (x y : Vertex n m s) :
    let z := eval m (input e k) (registers x.val y.val) (adjacencyCode s)
    z = 0 ∨ z = 1 := by
  dsimp only
  rw [adjacencyCode,eval,Bin.apply]
  split <;> simp

end WienerOrientations.Word.Emitter
