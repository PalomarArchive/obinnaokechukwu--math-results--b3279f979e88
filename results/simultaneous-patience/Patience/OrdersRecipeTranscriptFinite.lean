module
public import Patience.OrdersRecipeTranscriptTM2
public import Patience.OrdersPreparedTensorFinite
public import Patience.OrdersActualPreparedReaderClock

/-! The actual standard three-read transcript controller has finite
states and finite typed alphabets. A physical bound counts the
original trace-bank words as well as the shared template and prepared
stream, without counting empty parked aliases as supplied inputs. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTranscriptTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)

noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .inl b => inferInstanceAs (Fintype (RecipeTranscriptPrefixTM2.Alphabet b))
  | .inr b => PreparedTensorReadTM2.bankSymbols b
instance phaseInitial : Inhabited Phase := ⟨.invalid⟩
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

theorem initial_bound (r : Result) (t : List Symbol) (z : List Bool) (s : RecipeTourTraceTM2.Stacks)
    (N : ℕ) (h : Bounded s N) :
    Bounded (initial r t z s).stk (max N (max t.length z.length)) := by
  intro b
  cases b with
  | inl b =>
    cases b with
    | trace b => exact (h b).trans (Nat.le_max_left _ _)
    | copy b =>
      cases b <;> first | exact Nat.zero_le _ | exact (Nat.le_max_left t.length z.length).trans (Nat.le_max_right _ _)
    | template => exact (Nat.le_max_right t.length z.length).trans (Nat.le_max_right _ _)
    | _ => exact Nat.zero_le _
  | inr b => exact Nat.zero_le _

def clock (N k : ℕ) := k*(1+4*(2*(N+4*k)+3))

theorem clock_mono {N N' k k' : ℕ} (hN : N≤N') (hk : k≤k') : clock N k≤clock N' k' := by
  unfold clock
  exact Nat.mul_le_mul hk (by gcongr)

theorem exact_tape_trace {r : Result} {t : List Symbol} {z : List Bool} {s : RecipeTourTraceTM2.Stacks}
    {N k : ℕ} {c : Cfg} (hN : Bounded s N)
    (h : Ticks (TM2.step machine) k (initial r t z s) c)
    (a : TapeCfg Alphabet Phase Register) (ha : TrCfg (initial r t z s) a) :
    ∃ b : TapeCfg Alphabet Phase Register, ∃ j≤clock (max N (max t.length z.length)) k,
      TrCfg c b ∧ Ticks (TM1.step (tr machine)) j a b := by
  obtain ⟨b,j,hj,hb,hr⟩ := translate_run machine h ha _ 4 (initial_bound r t z s N hN) stack_calls
  exact ⟨b,j,by simpa [clock,Nat.mul_comm 4 k] using hj,hb,hr⟩

open PreparedReaderPolynomial

/-- Polynomial majorant for the actual three-read transcript in the raw
binary fit width; each reader invocation includes all field work. -/
def transcriptClock (A u : ℕ) : ℕ :=
  10*streamLength A u+5+3*(2*u+16*paddedWidth A u+10+readClock A u+4)+2

theorem expanded_price_bound {A R u : ℕ} (hR : 0<R) (hfit : R<2^u) :
    let w := W (lastLevel A R+1) R
    let fs := recipe A R
    10*(TensorStreamMachine.prepared w fs).length+5+
      3*(RecipePreparedQueryLoadMachine.price u w+PreparedTensorReadTM2.readPrice w fs+4)+2≤
      transcriptClock A u := by
  dsimp only
  have hw := (width_and_count (A:=A) hR hfit).1
  have hs := prepared_length (A:=A) hR hfit
  have hr := actual_read_price (A:=A) hR hfit
  unfold transcriptClock RecipePreparedQueryLoadMachine.price
  gcongr

theorem selected_read_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u) :
    readPrice u (W (lastLevel A R+1) R) (recipe A R)≤transcriptClock A u := by
  exact expanded_price_bound hR hfit

open Patience.TourOracle

/-- True receipt from the actual translated transcript machine; the
proof includes full reader execution and preserves literal final owners. -/
theorem encoded_transcript_one_tape {u w N : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (r : Result) (z : List Bool) (hz : z.length=w) (s : RecipeTourTraceTM2.Stacks) (xs : List Address)
    (h : RecipeTourTraceTM2.output r s=xs.map (RecipeTourFirstReadMachine.encode u))
    (hBounds : RecipePreparedReadController.InBounds u fs xs) (hN : Bounded s N)
    (a : TapeCfg Alphabet Phase Register)
    (ha : TrCfg (initial r (TensorStreamMachine.prepared w fs) z s) a) :
    ∃ b : TapeCfg Alphabet Phase Register,
      ∃ k≤clock (max N (max (TensorStreamMachine.prepared w fs).length w)) (readPrice u w fs),
      ∃ receipt s' v,
      TrCfg ⟨some (.done receipt),v,owned (RecipeTranscriptPrefixTM2.owned z s'
          (tapes w fs receipt.count.val) (residual w receipt.count.val))⟩ b ∧
      Ticks (TM1.step (tr machine)) k a b ∧
      receipt.count.val=xs.length ∧ receipt.bits=xs.map (answerAt (oracle fs)) := by
  obtain ⟨n,hn,receipt,s',v,e,hc,hb⟩ := encoded_transcript hw fs hF r z hz s xs h hBounds
  obtain ⟨b,k,hk,hb',hr⟩ := exact_tape_trace hN e a ha
  rw [hz] at hk
  exact ⟨b,k,hk.trans (clock_mono (Nat.le_refl _) hn),receipt,s',v,hb',hr,hc,hb⟩

end Patience.Orders.Query.RecipeTranscriptTM2
