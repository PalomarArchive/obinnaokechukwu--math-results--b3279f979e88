module
public import Patience.OrdersRectangleSerialCoreTM2

/-! # Finite ordinary tape compilation of the complete serial wrapper
Bound the actual core bank growth by its counted stack actions, charge
the real terminal output length, and execute the standard TM1 compiler
from the canonical one-stream binary input. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialCoreTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls Bounded)
open CountedTapeShuttle (TapeCfg)
variable {B C O : Type} {Γ : B → Type} [DecidableEq B]

omit [DecidableEq B] in
instance [∀ k,Fintype (Γ k)] (k : Bank B) : Fintype (Alphabet Γ k) :=
  match k with | none => inferInstanceAs (Fintype (Option Bool)) | some k => inferInstanceAs (Fintype (Γ k))

omit [DecidableEq B] in
instance [Finite C] [Finite O] : Finite (Phase C O) := by
  let f : Phase C O → RectangleSerialInputTM2.Phase ⊕ (C ⊕ ((O × RectangleSerialOutputTM2.Phase Unit) ⊕ Bool)) :=
    fun | .parse p=>.inl p | .core p=>.inr (.inl p) | .serialize o p=>.inr (.inr (.inl (o,p)))
        | .stop=>.inr (.inr (.inr false)) | .invalid=>.inr (.inr (.inr true))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])
omit [DecidableEq B] in
noncomputable instance [Finite C] [Finite O] : Fintype (Phase C O) := Fintype.ofFinite _
omit [DecidableEq B] in
instance : Inhabited (Phase C O) := ⟨.parse (.read (RectangleSerialInputTM2.front .rows))⟩

variable (outBank : O → B) (outSymbols : ∀ o : O, Γ (outBank o) ≃ Bool)
variable (e : RawLayout Γ) (start : C) (core : CoreMachine Γ C) (mode : C → Option O)

omit [DecidableEq B] in
private theorem stmt_support [Finite C] [Finite O] (q : Stmt Γ C O) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _=>Finset.mem_univ _
  | halt => trivial

theorem finite_support [Finite C] [Finite O] :
    ∃ S, TM1.Supports (tr (machine outBank outSymbols e start core mode)) S := by
  have h : TM2.Supports (machine outBank outSymbols e start core mode) Finset.univ :=
    ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩

theorem core_input_bound (w m n rank q i j : ℕ) (s : CoreStacks Γ)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk)
    (hRest : ∀ b, (∀ k,b≠e.slot k) → s b=[]) :
    Bounded s w := by
  intro b
  by_cases he : ∃ k,b=e.slot k
  · obtain ⟨k,rfl⟩ := he
    have h := RectangleRawSimpleTM2.rawInput_bound w m n rank q i j none k
    rw [←hRaw] at h
    simpa only [project,List.length_map] using h
  · rw [hRest b (fun k hh=>he ⟨k,hh⟩)]
    exact Nat.zero_le _

theorem core_size {a b : CoreCfg Γ C} {k : ℕ} (h : Ticks (TM2.step core) k a b)
    (N M : ℕ) (hN : Bounded a.stk N) (hM : ∀ p, stackCalls (core p)≤M) :
    Bounded b.stk (N+k*M) := by
  induction h generalizing N with
  | nil a => simpa only [Nat.zero_mul,Nat.add_zero] using hN
  | @cons n a b c h ht ih =>
    rcases a with ⟨l,v,s⟩
    cases l with
    | none => cases h
    | some p =>
      have ha : TM2.stepAux (core p) v s=b := Option.some.inj h
      have hs := CountedStackCompiler.statement_size (core p) v N hN
      rw [ha] at hs
      have hB := CountedStackCompiler.bound_mono hs (Nat.add_le_add_left (hM p) N)
      exact CountedStackCompiler.bound_mono (ih (N+M) hB) (by rw [Nat.succ_mul];omega)

def tapeInputWidth (w m n rank q i j : ℕ) : TapeCfg (Alphabet Γ) (Phase C O) Register :=
  TM1.init (trInit none (RectangleSerialInputTM2.wire w m n rank q i j))
def tapeInput (m n rank q i j : ℕ) : TapeCfg (Alphabet Γ) (Phase C O) Register :=
  tapeInputWidth (RectangleSerialInputTM2.commonWidth m n rank q i j) m n rank q i j

theorem tapeInputWidth_relation (w m n rank q i j : ℕ) :
    TrCfg (initial (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
      (tapeInputWidth (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j) := by
  have h : TrCfg (TM2.init none (RectangleSerialInputTM2.wire w m n rank q i j) : Cfg Γ C O)
      (tapeInputWidth (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j) :=
    @trCfg_init (Bank B) (Alphabet Γ) (Phase C O) Register _ _ _ none
      (RectangleSerialInputTM2.wire w m n rank q i j)
  have he : (TM2.init none (RectangleSerialInputTM2.wire w m n rank q i j) : Cfg Γ C O)=
      initial (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j := by
    unfold TM2.init initial
    congr 1
    funext b
    cases b <;> rfl
  rw [he] at h
  exact h

omit [DecidableEq B] in
theorem initial_bound (w m n rank q i j : ℕ) :
    Bounded (initial (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j).stk (6*(w+1)) := by
  intro k
  cases k with
  | none => exact le_of_eq (RectangleSerialInputTM2.wire_length ..)
  | some k => exact Nat.zero_le _

def fullClock (w T M : ℕ) := 12*w+17+T+2*(w+T*M)
def tapeClock (w T M : ℕ) :=
  let P := fullClock w T M
  let G := max 1 M
  P*(1+G*(2*(6*(w+1)+P*G)+3))

/-- Standard single-tape execution of the whole serial-input-to-output
machine; the actual output length is bounded by the actual core transition
count and per-step stack charge, not assumed freely available. -/
theorem encoded_full_one_tape (w m n rank q i j k T M : ℕ)
    (s t : CoreStacks Γ) (p : C) (v r : Register) (o : O)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk)
    (hRest : ∀ b, (∀ x,b≠e.slot x) → s b=[])
    (hCore : Ticks (TM2.step core) k ⟨some start,none,s⟩ ⟨some p,v,t⟩)
    (hHalt : TM2.step core ⟨some p,v,t⟩=some ⟨none,r,t⟩)
    (hMode : mode p=some o) (hk : k≤T) (hM : ∀ p,stackCalls (core p)≤M) :
    ∃ y : TapeCfg (Alphabet Γ) (Phase C O) Register,∃ z≤tapeClock w T M,
      TrCfg ⟨none,none,finalStacks outBank outSymbols o t⟩ y ∧
      Ticks (TM1.step (tr (machine outBank outSymbols e start core mode))) z
        (tapeInputWidth (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j) y := by
  have hs := core_input_bound e w m n rank q i j s hRaw hRest
  have hB := core_size core hCore w M hs hM
  have hOutput : (outputWord outBank outSymbols o t).length≤w+k*M := by
    simpa only [outputWord,List.length_map] using hB (outBank o)
  have hmul := Nat.mul_le_mul_right M hk
  have htime : 12*w+12+k+1+(2*(outputWord outBank outSymbols o t).length+4)≤fullClock w T M := by
    unfold fullClock
    omega
  obtain ⟨y,z,hz,hy,hY⟩ := CountedStackCompiler.translate_run
    (machine outBank outSymbols e start core mode)
    (encoded_full outBank outSymbols e start core mode w m n rank q i j k s t p v r o hRaw hRest hCore hHalt hMode)
    (tapeInputWidth_relation (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j) (6*(w+1)) (max 1 M)
    (initial_bound (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
    (stack_calls outBank outSymbols e start core mode M hM)
  refine ⟨y,z,hz.trans ?_,hy,hY⟩
  unfold tapeClock
  apply Nat.mul_le_mul htime
  gcongr

end Patience.Orders.Query.RectangleSerialCoreTM2
