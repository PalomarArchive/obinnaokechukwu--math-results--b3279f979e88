module
public import Patience.OrdersRecipePreparedQueryLoadMachine

/-! # One actual prepared transcript read with terminal bit
The address loader's terminal state is the literal start of the existing
clocked tensor execution. The final empty stream physically exhausts with the
same answer bit; a finite retirement transition moves out its residual word
banks and the bit. This is a staged execution certificate, not a fused run. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedSingleRead

open Patience.Orders.Binary Patience.TourOracle
open TensorPreparedTrace

abbrev Head := TensorStreamHeadMachine.Config
abbrev Word := List Bool
abbrev Read := RecipeTourFirstReadMachine.Read
abbrev Tape := PreparedTapeCopiesMachine.Tape

def finishedLeft : List Factor → ℕ → ℕ
  | [],x => x
  | _::fs,x => finishedLeft fs (leftTail x fs)

def finished (w : ℕ) (b : Bool) (fs : List Factor) (i j : ℕ) : Head :=
  .exhausted b (bits w (finishedLeft fs i)) (bits w (finishedLeft fs j)) ⟨.exhausted,[],[],[]⟩

inductive Terminal
  | active (head : Head)
  | answer (bit : Bool) (left right : Word)
deriving DecidableEq, Repr

def retire : Terminal → Terminal
  | .active (.exhausted b x y ⟨.exhausted,[],[],[]⟩) => .answer b x y
  | q => q

def terminalBit : Terminal → Option Bool
  | .answer b _ _ => some b
  | _ => none

/-- The terminal exists in the same clocked run. In the nonempty case the
clocked tail already starts on the actual transferred remainder words. -/
theorem clocked_terminal {w : ℕ} {s : Bool} {fs : List Factor} {i j : ℕ} {b : Bool} {ticks : ℕ}
    (h : Clocked w s fs i j b ticks) :
    ∃ n≤2, TensorStreamHeadMachine.run n
      (load w b [] (finishedLeft fs i) (finishedLeft fs j))=finished w b fs i j := by
  induction h with
  | nil s i j stop => exact stop
  | cons s f fs i j z head tail ih => exact ih

theorem retire_finished (w : ℕ) (b : Bool) (fs : List Factor) (i j : ℕ) :
    retire (.active (finished w b fs i j))=
      .answer b (bits w (finishedLeft fs i)) (bits w (finishedLeft fs j)) := rfl

theorem physical_oracle_eq {w : ℕ} {fs : List Factor} (hF : width fs<2^w)
    (i j : Fin (width fs)) :
    (binaryTensor w fs i j).1=answerAt (oracle fs) (i,j) := by
  rw [binaryTensor_spec w fs i j hF]
  exact (countedTensor_correct fs i j).trans (oracle_on fs i j).symm

def price (u w : ℕ) (fs : List Factor) : ℕ :=
  RecipePreparedQueryLoadMachine.price u w + preparedStepBound w fs + 1

structure Executed (u w : ℕ) (fs : List Factor) (z : Word) (i j : ℕ) (b : Bool) (ticks : ℕ) : Prop where
  loadTime : ∃ n≤RecipePreparedQueryLoadMachine.price u w,
    RecipePreparedQueryLoadMachine.run n
      (RecipePreparedQueryLoadMachine.start (TensorStreamMachine.prepared w fs) z ⟨bits u i,bits u j⟩)=
      .done z (load w true fs i j)
  clock : ∃ n≤preparedStepBound w fs, Clocked w true fs i j b n ∧
    ∃ k≤RecipePreparedQueryLoadMachine.price u w,
      RecipePreparedQueryLoadMachine.run k
        (RecipePreparedQueryLoadMachine.start (TensorStreamMachine.prepared w fs) z ⟨bits u i,bits u j⟩)=
        .done z (load w true fs i j) ∧ ticks=k+n+1
  terminal : ∃ n≤2, TensorStreamHeadMachine.run n
    (load w b [] (finishedLeft fs i) (finishedLeft fs j))=finished w b fs i j
  retire : retire (.active (finished w b fs i j))=
    .answer b (bits w (finishedLeft fs i)) (bits w (finishedLeft fs j))

theorem physical_read {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (z : Word) (hz : z.length=w) (i j : Fin (width fs)) (hi : i.val<2^u) (hj : j.val<2^u) :
    ∃ ticks≤price u w fs, Executed u w fs z i.val j.val (answerAt (oracle fs) (i,j)) ticks := by
  obtain ⟨k,hk,hload⟩ := RecipePreparedQueryLoadMachine.physical_prepared_load fs z hz hi hj
  obtain ⟨n,hn,hc⟩ := prepared_source_sign_bounded hw fs hF i j
  rw [physical_oracle_eq hF i j] at hc
  refine ⟨k+n+1,by unfold price;omega,⟨⟨k,hk,hload⟩,⟨n,hn,hc,k,hk,hload,rfl⟩,
    clocked_terminal hc,retire_finished ..⟩⟩

end Patience.Orders.Query.RecipePreparedSingleRead
