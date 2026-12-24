module
public import Patience.OrdersSquareOuterTM2

/-! # Actual finite support and source square clock
All four standard programs are over finite source controls and their
literal dependent finite bank alphabets. The outer source loop's bound
is polynomial in the field cardinality 3^a (not in the coefficient value
or an arbitrary supplied exponential parameter). -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Turing Turing.TM2to1 Patience.Orders.Binary
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open CountedStackCompiler (Bounded)

noncomputable instance RootGateTM2.bankSymbols : ∀ k : RootGateTM2.Bank,Fintype (RootGateTM2.Alphabet k)
  | .y _ => inferInstanceAs (Fintype K)
  | .index => inferInstanceAs (Fintype Unit)
  | .square k | .multiple k => ProductGateTM2.bankSymbols k
  | .lookup k => TernaryLookupTM2.bankSymbols k
  | .out => inferInstanceAs (Fintype Bool)
noncomputable instance RootScanTM2.bankSymbols : ∀ k : RootScanTM2.Bank,Fintype (RootScanTM2.Alphabet k)
  | .index _ | .remaining => inferInstanceAs (Fintype Unit)
  | .scratch => inferInstanceAs (Fintype K)
  | .gate k => RootGateTM2.bankSymbols k
  | .out => inferInstanceAs (Fintype Bool)
noncomputable instance SquareWitnessSelectorTM2.bankSymbols :
    ∀ k : SquareWitnessSelectorTM2.Bank,Fintype (SquareWitnessSelectorTM2.Alphabet k)
  | .scan k=>RootScanTM2.bankSymbols k
  | .scratch=>inferInstanceAs (Fintype K)
  | .out=>inferInstanceAs (Fintype Bool)

namespace SquareOuterTM2

noncomputable instance bankSymbols : ∀ k : Bank,Fintype (Alphabet k)
  | .inner k=>SquareWitnessSelectorTM2.bankSymbols k
  | .scratch=>inferInstanceAs (Fintype K)
  | .out=>inferInstanceAs (Fintype Bool)

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase
instance : Inhabited Phase :=
  ⟨SquareOuterMachine.control (SquareOuterMachine.start [] [])⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem initial_bound {a : ℕ} (m x : Word a) (v : Register) :
    Bounded (active (SquareOuterMachine.start (TernaryIterator.encode m) (TernaryIterator.encode x)) v).stk a := by
  intro k
  fin_cases k <;> first | exact Nat.zero_le _ | exact (TernaryIterator.encode_length _).le

def clock (a : ℕ) := 5*a+2+3^a*SquareOuterMachine.outerPrice a
def cardinalClock (M : ℕ) := 5*M+2+M*(5*M+2+M*((2*M+1)*(110*M+83)+12*M+12)+5*M+6)

private theorem degree_le_card (a : ℕ) : a≤3^a := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    rw [pow_succ]
    have h : 0<3^a := by positivity
    omega

theorem clock_bound {a M : ℕ} (h : 3^a≤M) : clock a≤cardinalClock M := by
  have ha := (degree_le_card a).trans h
  unfold clock cardinalClock SquareOuterMachine.outerPrice SquareOuterMachine.innerBound
    SquareWitnessSelector.selectPrice SquareWitnessSelector.testBound
  have hb : (2*a+1)*(110*a+83)+6*a+5+6*a+7≤(2*M+1)*(110*M+83)+12*M+12 := by
    have h0 : (2*a+1)*(110*a+83)≤(2*M+1)*(110*M+83) := by gcongr
    omega
  gcongr

theorem encoded_square {a : ℕ} (m x : Word a) (v : Register) :
    ∃ k≤clock a,∃ r,∃ z : Source,
      z.phase=.done ∧ z.out=[(Gates.squareRun m x).1] ∧
      Ticks (TM2.step machine) k
        (active (SquareOuterMachine.start (TernaryIterator.encode m) (TernaryIterator.encode x)) v) (active z r) := by
  obtain ⟨k,hk,hphase,ho⟩ := SquareOuterMachine.squareRun_bit_input m x
  obtain ⟨r,hr⟩ := exact_run k (SquareOuterMachine.start (TernaryIterator.encode m) (TernaryIterator.encode x)) v
  exact ⟨k,hk,r,_,hphase,ho,hr⟩

/-- Actual standard tape computation through the square output boundary;
the surrounding FullField controller supplies its own final halt. -/
theorem encoded_square_one_tape {a M : ℕ} (m x : Word a) (hM : 3^a≤M) (v : Register)
    (t : TapeCfg Alphabet Phase Register)
    (ht : TrCfg (active (SquareOuterMachine.start (TernaryIterator.encode m) (TernaryIterator.encode x)) v) t) :
    let T := cardinalClock M
    ∃ y : TapeCfg Alphabet Phase Register,∃ k≤T*(1+4*(2*(M+4*T)+3)),∃ r,∃ z : Source,
      z.phase=.done ∧ z.out=[(Gates.squareRun m x).1] ∧ TrCfg (active z r) y ∧
      Ticks (TM1.step (tr machine)) k t y := by
  intro T
  obtain ⟨k,hk,r,z,hz,ho,h⟩ := encoded_square m x v
  have hT : k≤T := hk.trans (clock_bound hM)
  have hB := CountedStackCompiler.bound_mono (initial_bound m x v) ((degree_le_card a).trans hM)
  obtain ⟨y,l,hl,hy,hr⟩ := CountedStackCompiler.translate_run machine h ht M 4 hB stack_calls
  exact ⟨y,l,hl.trans (Nat.mul_le_mul hT (by omega)),r,z,hz,ho,hy,hr⟩

end SquareOuterTM2
end Patience.Orders.FieldSearch
