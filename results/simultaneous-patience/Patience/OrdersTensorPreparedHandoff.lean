module
public import Patience.OrdersTensorStreamGenerator
public import Patience.OrdersPreparedTensorPolynomial

/-! # Use the generated physical metadata as the actual query source bank
The handoff is a single finite control transition. It does not copy the
stream or recompute the width. The remaining generator banks, including
the final numeric product accumulator, are carried unchanged.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorPreparedHandoff

open Patience.Orders Patience.Orders.Binary
open TensorPreparedTrace

abbrev Generator := TensorStreamGenerator.Config
abbrev Head := TensorStreamHeadMachine.Config

inductive Config
  | prepare (xs ys : List Bool) (gen : Generator)
  | handoff (leftover : List TensorStreamGenerator.Symbol)
      (mul : MultiplicationMachine.Config) (query : Head)
deriving DecidableEq, Repr

abbrev Control := TensorStreamGenerator.Control ⊕
  (MultiplicationMachine.Phase × AdditionMachine.Control × TensorStreamHeadMachine.Control)

open Patience.Orders.FieldSearch

private theorem fullFinite : Finite FullFieldMachine.Control := by
  let _ : Finite CountedModulusMachine.Control := inferInstance
  let _ : Finite SquareOuterMachine.Control := inferInstance
  unfold FullFieldMachine.Control
  infer_instance

private theorem paleyFinite : Finite DecodedPaleyQueryMachine.Control := by
  let _ : Finite FullFieldMachine.Control := fullFinite
  let _ : Finite PaleyAddressDecodeMachine.Control := inferInstance
  unfold DecodedPaleyQueryMachine.Control
  infer_instance

private theorem dispatchFinite : Finite FactorDispatchMachine.Control := by
  let _ : Finite DecodedPaleyQueryMachine.Control := paleyFinite
  unfold FactorDispatchMachine.Control
  infer_instance

private theorem headFinite : Finite RadixFactorHeadMachine.Control := by
  let _ : Finite FactorDispatchMachine.Control := dispatchFinite
  unfold RadixFactorHeadMachine.Control
  infer_instance

private theorem streamHeadFinite : Finite TensorStreamHeadMachine.Control := by
  let _ : Finite RadixFactorHeadMachine.Control := headFinite
  unfold TensorStreamHeadMachine.Control
  infer_instance

theorem control_finite : Finite Control := by
  let _ : Finite TensorStreamHeadMachine.Control := streamHeadFinite
  unfold Control
  infer_instance

def control : Config → Control
  | .prepare _ _ c => .inl (TensorStreamGenerator.control c)
  | .handoff _ m q => .inr (m.pc,m.sub.pc,TensorStreamHeadMachine.control q)

def step : Config → Config
  | .prepare xs ys c =>
    if c.phase=.done then
      .handoff c.source c.mul (.load true xs ys (TensorStreamMachine.start c.out))
    else .prepare xs ys (TensorStreamGenerator.step c)
  | .handoff a m q => .handoff a m q

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem generator_done_stable (n : ℕ) (c : Generator) (h : c.phase=.done) :
    TensorStreamGenerator.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [TensorStreamGenerator.run,TensorStreamGenerator.step,h] using ih

theorem lift_generator (n : ℕ) (c d : Generator) (xs ys : List Bool)
    (h : TensorStreamGenerator.run n c=d) :
    ∃ k≤n, run k (.prepare xs ys c)=.prepare xs ys d := by
  induction n generalizing c with
  | zero =>
    change c=d at h
    subst d
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases he : c.phase=.done
    · rw [generator_done_stable _ c he] at h
      subst d
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,ek⟩ := ih (TensorStreamGenerator.step c) h
      exact ⟨k+1,by omega,by simpa only [run,step,he,ite_false] using ek⟩

def leftoverWidth (w n : ℕ) : MultiplicationMachine.Config :=
  ⟨.done,[],[],bits (w+1) n,[],[],MultiplicationMachine.cleanInner⟩

def start (w : ℕ) (fs : List Factor) (i j : ℕ) : Config :=
  .prepare (bits w i) (bits w j) (TensorStreamGenerator.start w fs)

theorem actual_handoff {w : ℕ} {fs : List Factor} {k i j : ℕ}
    (h : TensorStreamGenerator.run k (TensorStreamGenerator.start w fs)=
      ⟨.done,[],leftoverWidth w (width fs),TensorStreamMachine.prepared w fs⟩) :
    ∃ n≤k+1, run n (start w fs i j)=
      .handoff [] (leftoverWidth w (width fs)) (load w true fs i j) := by
  obtain ⟨n,hn,hg⟩ := lift_generator _ _ _ (bits w i) (bits w j) h
  refine ⟨n+1,by omega,?_⟩
  rw [run_add]
  change run 1 (run n (.prepare (bits w i) (bits w j) (TensorStreamGenerator.start w fs)))=_
  rw [hg]
  rfl

theorem generated_oracle_polynomial (A R : ℕ) (hR : 4≤R) (i j : Fin (width (recipe A R))) :
    let w := inputLength R
    let fs := recipe A R
    ∃ prep query,
      prep≤TensorStreamGenerator.selectedGenerationBound A R+1 ∧
      query≤selectedStepBound A R ∧
      run prep (start w fs i.val j.val)=
        .handoff [] (leftoverWidth w (width fs)) (load w true fs i.val j.val) ∧
      Clocked w true fs i.val j.val (oracle fs i.val j.val) query := by
  obtain ⟨k,hk,he⟩ := TensorStreamGenerator.selected_generates_prepared A R (by omega)
  obtain ⟨prep,hp,hf⟩ := actual_handoff (i := i.val) (j := j.val) he
  obtain ⟨q,hq,h⟩ := selected_source_sign_bounded A R hR i j
  exact ⟨prep,q,hp.trans (Nat.add_le_add_right hk 1),hq,hf,h⟩

end Patience.Orders.Query.TensorPreparedHandoff
