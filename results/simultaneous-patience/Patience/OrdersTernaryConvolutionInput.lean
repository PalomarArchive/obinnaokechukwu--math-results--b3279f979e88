module
public import Patience.OrdersTernaryConvolutionStream

/-! # One source convolution coefficient from canonical stored words

Two unary stacks, each containing t+1 tokens, bound physical selection.
The two stream builders execute first; the multiply-add machine consumes
their output directly from the same physical stacks. The consumed input
prefixes are not restored. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryConvolutionInput

inductive Phase where
  | buildLeft
  | buildRight
  | accumulate
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 3
  | .buildLeft => 0
  | .buildRight => 1
  | .accumulate => 2

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode])

structure Control where
  phase : Phase
  left : TernaryConvolutionStream.Control
  right : TernaryConvolutionStream.Control
  acc : TernaryConvolutionMachine.Control

instance : Finite Control :=
  Finite.of_injective (fun c => (c.phase,c.left,c.right,c.acc))
    (by intro a b e; cases a; cases b; simp_all [Prod.ext_iff])

structure Config where
  stage : Phase
  left : TernaryConvolutionStream.Config
  right : TernaryConvolutionStream.Config
  acc : TernaryConvolutionMachine.Control
  output : List K
deriving DecidableEq, Repr

def control (c : Config) : Control := ⟨c.stage,c.left.pc,c.right.pc,c.acc⟩

/-- The accumulator's operand stacks name left.forward and right.backward;
entering this phase does not move either physical stack. -/
def accView (c : Config) : TernaryConvolutionMachine.Config := ⟨c.acc,c.left.forward,c.right.backward,c.output⟩

def step (c : Config) : Config :=
  match c.stage with
  | .buildLeft =>
    if c.left.pc=.done then { c with stage := .buildRight }
    else { c with left := TernaryConvolutionStream.step c.left }
  | .buildRight =>
    if c.right.pc=.done then { c with stage := .accumulate }
    else { c with right := TernaryConvolutionStream.step c.right }
  | .accumulate =>
    let q := TernaryConvolutionMachine.step (accView c)
    { c with
      acc := q.pc
      left := { c.left with forward := q.xs }
      right := { c.right with backward := q.ys }
      output := q.output }

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (ml mr : Bool) (xs ys : List K) (leftCount rightCount : List Unit) : Config :=
  ⟨.buildLeft,TernaryConvolutionStream.start ml true xs leftCount,TernaryConvolutionStream.start mr false ys rightCount,.left 0,[]⟩

private theorem stream_done (c : TernaryConvolutionStream.Config) (h : c.pc=.done) : TernaryConvolutionStream.step c=c := by
  simp [TernaryConvolutionStream.step,h]

private theorem stream_stutter (c : TernaryConvolutionStream.Config) (h : c.pc=.done) (n : ℕ) : TernaryConvolutionStream.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TernaryConvolutionStream.run,stream_done _ h,ih]

theorem buildLeft (n : ℕ) (c : Config) (cs : TernaryConvolutionStream.Config)
    (hp : c.stage=.buildLeft) (hd : TernaryConvolutionStream.run n c.left = cs) (ht : cs.pc=.done) :
    ∃ k≤n+1, run k c={c with left := cs, stage := .buildRight} := by
  induction n generalizing c with
  | zero =>
    change c.left=cs at hd
    have q : c.left.pc=.done := by rw [hd]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←hd]
  | succ n ih =>
    by_cases q : c.left.pc=.done
    · rw [stream_stutter _ q] at hd
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←hd]
    · obtain ⟨j,hj,h⟩ := ih {c with left := TernaryConvolutionStream.step c.left} hp hd
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with left := TernaryConvolutionStream.step c.left} by simp [step,hp,q]]
      exact h

theorem buildRight (n : ℕ) (c : Config) (cs : TernaryConvolutionStream.Config)
    (hp : c.stage=.buildRight) (hd : TernaryConvolutionStream.run n c.right = cs) (ht : cs.pc=.done) :
    ∃ k≤n+1, run k c={c with right := cs, stage := .accumulate} := by
  induction n generalizing c with
  | zero =>
    change c.right=cs at hd
    have q : c.right.pc=.done := by rw [hd]; exact ht
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←hd]
  | succ n ih =>
    by_cases q : c.right.pc=.done
    · rw [stream_stutter _ q] at hd
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←hd]
    · obtain ⟨j,hj,h⟩ := ih {c with right := TernaryConvolutionStream.step c.right} hp hd
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with right := TernaryConvolutionStream.step c.right} by simp [step,hp,q]]
      exact h

theorem accumulator_view (n : ℕ) (c : Config) (h : c.stage=.accumulate) :
    accView (run n c) = TernaryConvolutionMachine.run n (accView c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hs : (step c).stage=.accumulate := by simp [step,h]
    change accView (run n (step c)) = TernaryConvolutionMachine.run n (TernaryConvolutionMachine.step (accView c))
    rw [ih _ hs]
    congr 1
    simp [step,accView,h]

theorem reverse_selected (m : Bool) (xs : List K) (t : ℕ) :
    (TernaryConvolutionStream.selected m xs (t+1)).reverse =
      List.ofFn (fun i : Fin (t+1) => TernaryConvolutionStream.coefficient m xs (t-i)) := by
  apply List.ext_getElem
  · simp [TernaryConvolutionStream.selected]
  · intro i h₁ h₂
    rw [List.getElem_reverse,List.getElem_ofFn]
    simp only [TernaryConvolutionStream.selected,List.getElem_ofFn,List.length_ofFn]
    congr 1

/-- Actual local transition bound for the exact existing recurrence from
canonical stored operands. Binary-to-unary count conversion is not metered. -/
theorem coefficient_input {a b : ℕ} (u : Word a) (v : Word b) (ml mr : Bool) (t : ℕ) :
    ∃ k≤10*(t+1)+7,
      accView (run k
        (start ml mr (TernaryIterator.encode u) (TernaryIterator.encode v)
          (List.replicate (t+1) ()) (List.replicate (t+1) ()))) =
      ⟨.done,[],[],[(Gates.coeffRun
        (fun i => if ml then monicCoeff u i else lower u i)
        (fun i => if mr then monicCoeff v i else lower v i) t (t+1)).1]⟩ := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let n := t+1
  let c := start ml mr xs ys (List.replicate n ()) (List.replicate n ())
  let lx : TernaryConvolutionStream.Config := ⟨.done,xs.drop n,[],[],TernaryConvolutionStream.selected ml xs n⟩
  let ry : TernaryConvolutionStream.Config := ⟨.done,ys.drop n,[],(TernaryConvolutionStream.selected mr ys n).reverse,[]⟩
  obtain ⟨j,hj,ej⟩ := buildLeft (5*n+2) c lx rfl (TernaryConvolutionStream.forward_run ml xs n) rfl
  let cl := {c with left := lx, stage := .buildRight}
  obtain ⟨k,hk,ek⟩ := buildRight (3*n+1) cl ry rfl (TernaryConvolutionStream.backward_run mr ys n) rfl
  refine ⟨j+k+(2*n+2),by dsimp [n] at *; omega,?_⟩
  change accView (run (j+k+(2*n+2)) c) = _
  rw [run_add (j+k) (2*n+2),run_add j k,ej]
  change accView (run (2*n+2) (run k cl))=_
  rw [ek]
  let cr := {cl with right := ry, stage := .accumulate}
  change accView (run (2*n+2) cr)=_
  rw [accumulator_view (2*n+2) cr (by rfl)]
  change TernaryConvolutionMachine.run (2*n+2) (TernaryConvolutionMachine.start (TernaryConvolutionStream.selected ml xs n) (TernaryConvolutionStream.selected mr ys n).reverse)=_
  dsimp only [xs,ys,n]
  rw [TernaryConvolutionStream.selected_word,reverse_selected]
  simp only [TernaryConvolutionStream.coefficient_word]
  exact TernaryConvolutionMachine.coefficient_stream
    (fun i => if ml then monicCoeff u i else lower u i)
    (fun i => if mr then monicCoeff v i else lower v i) t

end Patience.Orders.FieldSearch.TernaryConvolutionInput
