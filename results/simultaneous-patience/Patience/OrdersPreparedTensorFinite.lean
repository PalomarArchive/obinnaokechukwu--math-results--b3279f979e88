module
public import Patience.OrdersPreparedFactorFinite
public import Patience.OrdersPreparedTensorReadTM2

/-! The actual reusable prepared-reader's finite alphabet and control.
This is the bank layout of the linked parser, factor evaluation and
numeric rearm controller, not a separate logical tape encoding. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedTensorReadTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open CountedStackCompiler

noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .input b => PreparedHeadInputsTM2.bankSymbols b
  | .factor b => FactorEvalTM2.bankSymbols b
instance phaseInitial : Inhabited Phase := ⟨.parse true (.parse .readTag)⟩
noncomputable section
deriving instance Fintype for Phase
end

theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
theorem register_finite : Finite Register := inferInstance
theorem register_inhabited : Nonempty Register := ⟨default⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ h | peek _ _ _ h | pop _ _ _ h | load _ _ h => exact h
  | branch _ _ _ h h' => exact ⟨h,h'⟩
  | goto _ => exact fun _=>Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S :=
  ⟨_,tr_supports machine ⟨Finset.mem_univ _,fun q _=>stmt_support (machine q)⟩⟩

theorem initial_bound (a : Bool) (s : List Symbol) (x y : List Bool) :
    Bounded (ready a s x y).stk (max s.length (max x.length y.length)) := by
  intro b
  cases b with
  | input b => exact PreparedHeadInputsTM2.initial_bound s x y none b
  | factor b => exact Nat.zero_le _

open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)

/-- Ordinary one-tape cost for the actual prepared reader, with the
physical stream length included in the input size. -/
def clock (N t : ℕ) := t*(1+4*(2*(N+4*t)+3))

theorem clock_mono (N : ℕ) {s t : ℕ} (h : s≤t) : clock N s≤clock N t := by
  unfold clock
  exact Nat.mul_le_mul h (by gcongr)

theorem exact_tape_trace {a : Bool} {s : List Symbol} {x y : List Bool}
    {k : ℕ} {z : Cfg} (h : Ticks (TM2.step machine) k (ready a s x y) z)
    (t : TapeCfg Alphabet Phase Register) (ht : TrCfg (ready a s x y) t) :
    ∃ u : TapeCfg Alphabet Phase Register, ∃ j≤clock (max s.length (max x.length y.length)) k,
      TrCfg z u ∧ Ticks (TM1.step (tr machine)) j t u := by
  obtain ⟨u,j,hj,hu,hr⟩ := translate_run machine h ht _ 4 (initial_bound a s x y) stack_calls
  exact ⟨u,j,by simpa [clock,Nat.mul_comm 4 k] using hj,hu,hr⟩

/-- The true finite prepared tensor value on its actual ordinary tape
encoding, including the physical terminal raw tails. -/
theorem encoded_read_one_tape {w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (i j : Fin (width fs)) (t : TapeCfg Alphabet Phase Register)
    (ht : TrCfg (start (TensorStreamMachine.prepared w fs) (bits w i.val) (bits w j.val)) t) :
    ∃ u : TapeCfg Alphabet Phase Register, ∃ k≤clock (max (TensorStreamMachine.prepared w fs).length w) (readPrice w fs),
      TrCfg (ended (oracle fs i.val j.val) (bits w 0) (bits w 0)) u ∧
      Ticks (TM1.step (tr machine)) k t u := by
  obtain ⟨n,hn,h⟩ := encoded_read hw fs hF i j
  obtain ⟨u,k,hk,hu,hr⟩ := exact_tape_trace h t ht
  simp only [bits_length,max_self] at hk
  exact ⟨u,k,hk.trans (clock_mono _ hn),hu,hr⟩

end Patience.Orders.Query.PreparedTensorReadTM2
