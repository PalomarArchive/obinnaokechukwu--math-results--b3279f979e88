module
public import Patience.OrdersRectangleSerialPolynomialRead
public import Patience.OrdersStackRegisterLinker

/-! # Serial parser and serializer for a finite arbitrary core register
The original Bool-register parser and serializer are executed literally via
their exact register views. The actual terminal core halt restores the
designated serial register image of none; tightening this API needs no
extra step or per-stack action. The parser still starts with one original
serial input track and output reuses that actual same physical track. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialCoreRegTM2
open Turing Function Patience.Orders.Binary StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)
open RectangleSerialFieldTM2 (serial)
variable {B C O τ : Type} {Γ : B → Type} [DecidableEq B]
open RectangleSerialCoreTM2 (Bank Alphabet Stacks CoreStacks RawLayout Phase wrap empty
  parseLayout coreLayout outputLayout outputWord finalStacks outputView)
abbrev CoreCfg (Γ : B → Type) (C τ : Type) := TM2.Cfg Γ C τ
abbrev CoreMachine (Γ : B → Type) (C τ : Type) := C → TM2.Stmt Γ C τ
abbrev Stmt (Γ : B → Type) (C O τ : Type) := TM2.Stmt (Alphabet Γ) (Phase C O) τ
abbrev Cfg (Γ : B → Type) (C O τ : Type) := TM2.Cfg (Alphabet Γ) (Phase C O) τ

variable (view : RegisterView (Option Bool) τ)
variable (outBank : O → B) (outSymbols : ∀ o : O, Γ (outBank o) ≃ Bool)
variable (e : RawLayout Γ) (start : C) (core : CoreMachine Γ C τ) (mode : C → Option O)
def finish (mode : C → Option O) (p : C) : τ → Phase C O :=
  fun _ => match mode p with | none => .invalid | some o => .serialize o (.seed ())
def machine : Phase C O → Stmt Γ C O τ
  | .parse p => relocate (parseLayout e) Phase.parse (fun _=>.core start) (liftStmt view (RectangleSerialInputTM2.machine p))
  | .core p => relocate coreLayout Phase.core (finish mode p) (core p)
  | .serialize o p => relocate (outputLayout outBank outSymbols o) (Phase.serialize o)
      (fun _=>.stop) (liftStmt view (RectangleSerialOutputTM2.machine p))
  | .stop | .invalid => .halt
def initial (w m n rank q i j : ℕ) : Cfg Γ C O τ :=
  ⟨some (.parse (.read (RectangleSerialInputTM2.front .rows))),view.put none,
    empty (RectangleSerialInputTM2.wire w m n rank q i j)⟩
def coreCfg (s : CoreCfg Γ C τ) : Cfg Γ C O τ :=
  ⟨s.l.map Phase.core,s.var,wrap [] s.stk⟩

omit [DecidableEq B] in
theorem stack_calls (M : ℕ) (h : ∀ p, stackCalls (core p)≤M) (p : Phase C O) :
    stackCalls (machine view outBank outSymbols e start core mode p)≤max 1 M := by
  cases p with
  | parse p => rw [machine,relocate_calls];rw [lift_calls];exact (RectangleSerialInputTM2.stack_calls p).trans (le_max_left ..)
  | core p => rw [machine,relocate_calls];exact (h p).trans (le_max_right ..)
  | serialize o p => rw [machine,relocate_calls];rw [lift_calls];exact (RectangleSerialOutputTM2.stack_calls p).trans (le_max_left ..)
  | stop | invalid => exact Nat.zero_le _

omit [DecidableEq B] in
private theorem parse_empty (e : RawLayout Γ) (input : List (Option Bool)) :
    project (parseLayout e) (empty input)=RectangleSerialInputTM2.startBanks input := by
  funext k
  cases k with
  | none => change List.map id _=_;rw [List.map_id_fun];rfl
  | some k => rfl
omit [DecidableEq B] in
private theorem parse_full (e : RawLayout Γ) (s : CoreStacks Γ) (w m n rank q i j : ℕ)
    (h : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk) :
    project (parseLayout e) (wrap [] s)=RectangleSerialInputTM2.endBanks w m n rank q i j := by
  funext k
  cases k with
  | none => rfl
  | some k => exact congrFun h k
omit [DecidableEq B] in
private theorem core_project (s : CoreStacks Γ) (input : List (Option Bool)) :
    project coreLayout (wrap input s)=s := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl

/-- The exact raw startup frame is reached from a single serial input bank.
The two hypotheses characterize the raw embedding and empty noninput banks;
there is no external data preparation or free stack copy. -/
theorem parse_prefix (w m n rank q i j : ℕ) (s : CoreStacks Γ)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk)
    (hRest : ∀ b, (∀ k, b≠e.slot k) → s b=[]) :
    Ticks (TM2.step (machine view outBank outSymbols e start core mode)) (12*w+12)
      (initial view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
      (coreCfg (O:=O) ⟨some start,view.put none,s⟩) := by
  let st := RectangleSerialInputTM2.endBanks w m n rank q i j
  have hp := RectangleSerialInputTM2.parse w m n rank q i j
  have hs : Ticks (TM2.step RectangleSerialInputTM2.machine) 1
      ⟨some (.next (RectangleSerialInputTM2.front .columnIndex)),none,st⟩ ⟨none,none,st⟩ := ticks_one rfl
  have ht := ticks_join hp hs
  have h0 : Related (parseLayout e) Phase.parse (fun _=>Phase.core (O:=O) start)
      (liftCfg view (RectangleSerialInputTM2.initial w m n rank q i j))
      (initial view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j) := ⟨rfl,rfl,parse_empty e _⟩
  obtain ⟨f,hF,hP,hFrame⟩ := halt_to_next (parseLayout e) Phase.parse (fun _=>Phase.core (O:=O) start)
    (liftStmt view ∘ RectangleSerialInputTM2.machine) (machine view outBank outSymbols e start core mode) (fun _=>rfl) (lift_run view _ ht) h0
  have hf : f=wrap [] s := by
    funext k
    by_cases hm : ∃ b, k=(parseLayout e).slot b
    · obtain ⟨b,rfl⟩ := hm
      have he : project (parseLayout e) f=project (parseLayout e) (wrap [] s) :=
        hP.trans (parse_full e s w m n rank q i j hRaw).symm
      exact (List.map_injective_iff.mpr ((parseLayout e).symbols b).symm.injective) (congrFun he b)
    · have hn : ∀ b,k≠(parseLayout e).slot b := fun b h=>hm ⟨b,h⟩
      have h := hFrame k hn
      cases k with
      | none => exact False.elim (hm ⟨none,rfl⟩)
      | some b =>
        exact h.trans (hRest b (fun x he => hn (some x) (congrArg some he))).symm
  rw [hf] at hF
  exact hF

private theorem core_active_step {p q : C} {v r : τ} {s t : CoreStacks Γ}
    (h : TM2.step core ⟨some p,v,s⟩=some ⟨some q,r,t⟩) :
    TM2.step (machine view outBank outSymbols e start core mode) (coreCfg (O:=O) ⟨some p,v,s⟩)=
      some (coreCfg (O:=O) ⟨some q,r,t⟩) := by
  have hA := SquareStackAux.embed_aux coreLayout Phase.core (finish mode p) (core p) q v r
    (wrap [] s) (wrap [] t)
    (by rw [core_project,core_project]; exact Option.some.inj h)
    (by intro k hk;cases k with
        | none=>rfl
        | some b=>exact False.elim (hk b rfl))
  exact congrArg some hA

theorem core_prefix {a z : CoreCfg Γ C τ} {k : ℕ}
    (h : Ticks (TM2.step core) k a z) (hz : z.l≠none) :
    Ticks (TM2.step (machine view outBank outSymbols e start core mode)) k (coreCfg (O:=O) a) (coreCfg (O:=O) z) := by
  induction h with
  | nil => exact .nil _
  | @cons n a d z h hd ih =>
    have hda : d.l≠none := by
      cases hd with
      | nil => exact hz
      | cons h _ =>
        intro he
        rcases d with ⟨l,v,s⟩
        change l=none at he
        subst l
        cases h
    rcases a with ⟨l,v,s⟩
    rcases d with ⟨l',v',s'⟩
    cases l with
    | none => cases h
    | some p =>
      cases l' with
      | none => exact False.elim (hda rfl)
      | some q => exact .cons (core_active_step view outBank outSymbols e start core mode h) (ih hz)

/-- Literal core halt moves control to the selected physical owner encoder,
with no change to its data bank. -/
theorem core_halt {p : C} {v r : τ} {s : CoreStacks Γ} {o : O}
    (h : TM2.step core ⟨some p,v,s⟩=some ⟨none,r,s⟩) (hm : mode p=some o) :
    Ticks (TM2.step (machine view outBank outSymbols e start core mode)) 1
      (coreCfg (O:=O) ⟨some p,v,s⟩) ⟨some (.serialize o (.seed ())),r,wrap [] s⟩ := by
  apply ticks_one
  have hC : TM2.stepAux (core p) v (project coreLayout (wrap [] s))=⟨none,r,s⟩ := by
    rw [core_project];exact Option.some.inj h
  let mid := TM2.stepAux (relocate coreLayout Phase.core (finish mode p) (core p)) v (wrap [] s)
  have hR := relocate_step coreLayout Phase.core (finish mode p) (core p) (wrap [] s) v
  rw [hC] at hR
  change Related coreLayout Phase.core (finish mode p) ⟨none,r,s⟩ mid at hR
  obtain ⟨hl,hv,hp⟩ := hR
  have hS : mid.stk=wrap [] s := by
    funext k
    cases k with
    | none => exact relocate_frame coreLayout Phase.core (finish mode p) (core p) (wrap [] s) v none (by intro b he;cases he)
    | some b =>
      have e := congrFun hp b
      change List.map id (mid.stk (some b))=s b at e
      rw [List.map_id_fun] at e
      exact e
  have he : mid=⟨some (.serialize o (.seed ())),r,wrap [] s⟩ := by
    rcases mid with ⟨l,v',s'⟩
    change l=some (Label Phase.core (finish mode p) ⟨none,r,s⟩) at hl
    change v'=r at hv
    change s'=wrap [] s at hS
    subst l;subst v';subst s'
    simp only [Label,finish,hm]
  exact congrArg some he

omit [DecidableEq B] in
private theorem output_project (o : O) (s : CoreStacks Γ) :
    project (outputLayout outBank outSymbols o) (wrap [] s)=outputView outBank outSymbols o s := by
  funext k
  cases k <;> rfl

private theorem final_project (o : O) (s : CoreStacks Γ) :
    project (outputLayout outBank outSymbols o) (finalStacks outBank outSymbols o s)=
      RectangleSerialFieldTM2.set (outputView outBank outSymbols o s)
        (serial (outputWord outBank outSymbols o s)) () [] := by
  funext k
  cases k with
  | none =>
    change List.map id _=_
    rw [List.map_id_fun]; exact (RectangleSerialFieldTM2.set_input ..).symm
  | some k =>
    cases k
    change (update s (outBank o) [] (outBank o)).map (outSymbols o)=_
    rw [Function.update_self,List.map_nil,RectangleSerialFieldTM2.set_owner]

theorem serial_output (o : O) (s : CoreStacks Γ) :
    Ticks (TM2.step (machine view outBank outSymbols e start core mode))
      (2*(outputWord outBank outSymbols o s).length+4)
      ⟨some (.serialize o (.seed ())),view.put none,wrap [] s⟩
      ⟨none,view.put none,finalStacks outBank outSymbols o s⟩ := by
  let b := outputView outBank outSymbols o s
  let z := RectangleSerialFieldTM2.set b (serial (outputWord outBank outSymbols o s)) () []
  have h := RectangleSerialOutputTM2.encode () b none rfl
  have he : Ticks (TM2.step RectangleSerialOutputTM2.machine) 1
      ⟨some .done,none,z⟩ ⟨none,none,z⟩ := ticks_one rfl
  have ht := ticks_join h he
  have h0 : Related (outputLayout outBank outSymbols o) (Phase.serialize o) (fun _=>Phase.stop (C:=C) (O:=O))
      (liftCfg view (⟨some (.seed ()),none,b⟩ : RectangleSerialOutputTM2.Cfg Unit))
      (⟨some (.serialize o (.seed ())),view.put none,wrap [] s⟩ : Cfg Γ C O τ) :=
    ⟨rfl,rfl,output_project outBank outSymbols o s⟩
  obtain ⟨f,hF,hP,hFrame⟩ := halt_to_next (outputLayout outBank outSymbols o) (Phase.serialize o)
    (fun _=>Phase.stop) (liftStmt view ∘ RectangleSerialOutputTM2.machine) (machine view outBank outSymbols e start core mode)
    (fun _=>rfl) (lift_run view _ ht) h0
  have hf : f=finalStacks outBank outSymbols o s := by
    funext k
    by_cases hm : ∃ b,k=(outputLayout outBank outSymbols o).slot b
    · obtain ⟨b,rfl⟩ := hm
      have hp : project (outputLayout outBank outSymbols o) f=
          project (outputLayout outBank outSymbols o) (finalStacks outBank outSymbols o s) :=
        hP.trans (final_project outBank outSymbols o s).symm
      exact (List.map_injective_iff.mpr ((outputLayout outBank outSymbols o).symbols b).symm.injective) (congrFun hp b)
    · have hn : ∀ b,k≠(outputLayout outBank outSymbols o).slot b := fun b h=>hm ⟨b,h⟩
      have hh := hFrame k hn
      cases k with
      | none => exact False.elim (hm ⟨none,rfl⟩)
      | some k =>
        have hk : k≠outBank o := fun h => hn (some ()) (congrArg some h)
        change f (some k)=update s (outBank o) [] k
        rw [Function.update_of_ne hk]
        exact hh
  rw [hf] at hF
  have stop : Ticks (TM2.step (machine view outBank outSymbols e start core mode)) 1
      ⟨some .stop,view.put none,finalStacks outBank outSymbols o s⟩
      ⟨none,view.put none,finalStacks outBank outSymbols o s⟩ := ticks_one rfl
  have hG := ticks_join hF stop
  exact hG

/-- Exact single actual shared-bank execution from serial input right through
the core's true terminal output mode and standard serial output halt. -/
theorem encoded_full (w m n rank q i j k : ℕ) (s t : CoreStacks Γ) (p : C)
    (v : τ) (o : O)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk)
    (hRest : ∀ b, (∀ x,b≠e.slot x) → s b=[])
    (hCore : Ticks (TM2.step core) k ⟨some start,view.put none,s⟩ ⟨some p,v,t⟩)
    (hHalt : TM2.step core ⟨some p,v,t⟩=some ⟨none,view.put none,t⟩)
    (hMode : mode p=some o) :
    Ticks (TM2.step (machine view outBank outSymbols e start core mode))
      (12*w+12+k+1+(2*(outputWord outBank outSymbols o t).length+4))
      (initial view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
      ⟨none,view.put none,finalStacks outBank outSymbols o t⟩ := by
  exact ticks_join (ticks_join (ticks_join
    (parse_prefix view outBank outSymbols e start core mode w m n rank q i j s hRaw hRest)
    (core_prefix view outBank outSymbols e start core mode hCore (by simp)))
    (core_halt view outBank outSymbols e start core mode hHalt hMode))
    (serial_output view outBank outSymbols e start core mode o t)


open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
open RectangleSerialCoreTM2 (core_input_bound fullClock tapeClock clockConstant tapeClock_polynomial
  totalClockConstant ReadCfg readCfg readMachine)

omit [DecidableEq B] in
private theorem stmt_support [Finite C] [Finite O] (q : Stmt Γ C O τ) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _=>Finset.mem_univ _
  | halt => trivial

theorem finite_support [Finite C] [Finite O] :
    ∃ S, TM1.Supports (tr (machine view outBank outSymbols e start core mode)) S := by
  have h : TM2.Supports (machine view outBank outSymbols e start core mode) Finset.univ :=
    ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩

theorem core_size {a b : CoreCfg Γ C τ} {k : ℕ} (h : Ticks (TM2.step core) k a b)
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

variable [Inhabited τ]

def tapeInputWidth (w m n rank q i j : ℕ) : TapeCfg (Alphabet Γ) (Phase C O) τ :=
  TM1.init (trInit none (RectangleSerialInputTM2.wire w m n rank q i j))
def tapeInput (m n rank q i j : ℕ) : TapeCfg (Alphabet Γ) (Phase C O) τ :=
  tapeInputWidth (RectangleSerialInputTM2.commonWidth m n rank q i j) m n rank q i j

theorem tapeInputWidth_relation (w m n rank q i j : ℕ) (hDefault : (default : τ)=view.put none) :
    TrCfg (initial view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
      (tapeInputWidth (Γ:=Γ) (C:=C) (O:=O) (τ:=τ) w m n rank q i j) := by
  have h : TrCfg (TM2.init none (RectangleSerialInputTM2.wire w m n rank q i j) : Cfg Γ C O τ)
      (tapeInputWidth (Γ:=Γ) (C:=C) (O:=O) (τ:=τ) w m n rank q i j) :=
    @trCfg_init (Bank B) (Alphabet Γ) (Phase C O) τ _ _ _ none
      (RectangleSerialInputTM2.wire w m n rank q i j)
  have he : (TM2.init none (RectangleSerialInputTM2.wire w m n rank q i j) : Cfg Γ C O τ)=
      initial view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j := by
    unfold TM2.init initial
    rw [hDefault]
    congr 1
    funext b
    cases b <;> rfl
  rw [he] at h
  exact h

omit [DecidableEq B] [Inhabited τ] in
theorem initial_bound (w m n rank q i j : ℕ) :
    Bounded (initial view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j).stk (6*(w+1)) := by
  intro k
  cases k with
  | none => exact le_of_eq (RectangleSerialInputTM2.wire_length ..)
  | some k => exact Nat.zero_le _

/-- Standard single-tape execution of the whole serial-input-to-output
machine; the actual output length is bounded by the actual core transition
count and per-step stack charge, not assumed freely available. -/
theorem encoded_full_one_tape (w m n rank q i j k T M : ℕ)
    (s t : CoreStacks Γ) (p : C) (v : τ) (o : O) (hDefault : (default : τ)=view.put none)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk)
    (hRest : ∀ b, (∀ x,b≠e.slot x) → s b=[])
    (hCore : Ticks (TM2.step core) k ⟨some start,view.put none,s⟩ ⟨some p,v,t⟩)
    (hHalt : TM2.step core ⟨some p,v,t⟩=some ⟨none,view.put none,t⟩)
    (hMode : mode p=some o) (hk : k≤T) (hM : ∀ p,stackCalls (core p)≤M) :
    ∃ y : TapeCfg (Alphabet Γ) (Phase C O) τ,∃ z≤tapeClock w T M,
      TrCfg ⟨none,view.put none,finalStacks outBank outSymbols o t⟩ y ∧
      Ticks (TM1.step (tr (machine view outBank outSymbols e start core mode))) z
        (tapeInputWidth (Γ:=Γ) (C:=C) (O:=O) (τ:=τ) w m n rank q i j) y := by
  have hs := core_input_bound e w m n rank q i j s hRaw hRest
  have hB := core_size core hCore w M hs hM
  have hOutput : (outputWord outBank outSymbols o t).length≤w+k*M := by
    simpa only [outputWord,List.length_map] using hB (outBank o)
  have hmul := Nat.mul_le_mul_right M hk
  have htime : 12*w+12+k+1+(2*(outputWord outBank outSymbols o t).length+4)≤fullClock w T M := by
    unfold fullClock
    omega
  obtain ⟨y,z,hz,hy,hY⟩ := CountedStackCompiler.translate_run
    (machine view outBank outSymbols e start core mode)
    (encoded_full view outBank outSymbols e start core mode w m n rank q i j k s t p v o hRaw hRest hCore hHalt hMode)
    (tapeInputWidth_relation view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j hDefault) (6*(w+1)) (max 1 M)
    (initial_bound view (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
    (stack_calls view outBank outSymbols e start core mode M hM)
  refine ⟨y,z,hz.trans ?_,hy,hY⟩
  unfold tapeClock
  apply Nat.mul_le_mul htime
  gcongr

omit [DecidableEq B] [Inhabited τ] in
/-- The old readout uses only the designated final physical tape, so its
clock is identical after changing the finished register type. -/
theorem final_read_same_tape (s : Stacks Γ) (y : TapeCfg (Alphabet Γ) (Phase C O) τ)
    (xs : List Bool) (h : TrCfg ⟨none,view.put none,s⟩ y)
    (hs : s none=RectangleSerialFieldTM2.serial xs) :
    (∀ i : ℕ,(((Tape.move Dir.right)^[i] y.Tape).head.2 none)=
      (RectangleSerialFieldTM2.serial xs).reverse[i]?) ∧
    ∃ z : ReadCfg Γ, z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z := by
  cases h with
  | mk L hL =>
    let y' : TapeCfg (Alphabet Γ) (Phase C O) (Option Bool) := ⟨none,none,Tape.mk' ∅ (addBottom L)⟩
    have h' : TrCfg (⟨none,none,s⟩ : RectangleSerialCoreTM2.Cfg Γ C O) y' := .mk L hL
    exact RectangleSerialCoreTM2.final_tape_read s y' xs h' hs

theorem encoded_polynomial_one_tape_read
    (m n rank q i j k T M a d : ℕ)
    (s t : CoreStacks Γ) (p : C) (v : τ) (o : O) (hDefault : (default : τ)=view.put none)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput
      (RectangleSerialInputTM2.commonWidth m n rank q i j) m n rank q i j none).stk)
    (hRest : ∀ b, (∀ x,b≠e.slot x) → s b=[])
    (hCore : Ticks (TM2.step core) k ⟨some start,view.put none,s⟩ ⟨some p,v,t⟩)
    (hHalt : TM2.step core ⟨some p,v,t⟩=some ⟨none,view.put none,t⟩)
    (hMode : mode p=some o) (hk : k≤T) (hM : ∀ p,stackCalls (core p)≤M)
    (hd : 1≤d) (hT : T≤a*(RectangleSerialInputTM2.commonWidth m n rank q i j+1)^d) :
    let L := RectangleSerialInputTM2.totalLength m n rank q i j
    let xs := outputWord outBank outSymbols o t
    ∃ y : TapeCfg (Alphabet Γ) (Phase C O) τ,∃ ticks,
    ∃ z : ReadCfg Γ,
      ticks+xs.length+2≤totalClockConstant M a*(L+1)^(2*d) ∧
      TrCfg ⟨none,view.put none,finalStacks outBank outSymbols o t⟩ y ∧
      Ticks (TM1.step (tr (machine view outBank outSymbols e start core mode))) ticks
        (tapeInput (Γ:=Γ) (C:=C) (O:=O) (τ:=τ) m n rank q i j) y ∧
      (∀ i : ℕ,(((Tape.move Dir.right)^[i] y.Tape).head.2 none)=
        (RectangleSerialFieldTM2.serial xs).reverse[i]?) ∧
      z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z := by
  intro L xs
  let w := RectangleSerialInputTM2.commonWidth m n rank q i j
  obtain ⟨y,ticks,ht,hy,hY⟩ := encoded_full_one_tape view outBank outSymbols e start core mode
      w m n rank q i j k T M s t p v o hDefault hRaw hRest hCore hHalt hMode hk hM
  obtain ⟨hCells,z,hz,hz'⟩ := final_read_same_tape view _ y xs hy rfl
  have h1 := tapeClock_polynomial w T M a d hd hT
  have hwL : w≤L := RectangleSerialInputTM2.width_bound ..
  have hsmall : w+1≤(L+1)^(2*d) :=
    (Nat.succ_le_succ hwL).trans (Nat.le_pow (by omega))
  have hpow : (w+1)^d≤(L+1)^(2*d) := by
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hwL) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hbig : (w+1)^(2*d)≤(L+1)^(2*d) :=
    Nat.pow_le_pow_left (Nat.succ_le_succ hwL) _
  have h2 : ticks≤clockConstant M*(a+1)^2*(L+1)^(2*d) :=
    ht.trans (h1.trans (Nat.mul_le_mul_left _ hbig))
  have hS := core_input_bound e w m n rank q i j s hRaw hRest
  have hB := core_size core hCore w M hS hM
  have hlen : xs.length≤w+k*M := by simpa only [xs,outputWord,List.length_map] using hB (outBank o)
  have hk' : k≤a*(L+1)^(2*d) := hk.trans (hT.trans (Nat.mul_le_mul_left _ hpow))
  have hm' := Nat.mul_le_mul_right M hk'
  have hscan : xs.length+2≤(a*M+3)*(L+1)^(2*d) := by
    have hpos : 1≤(L+1)^(2*d) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul]
    have hm'' : k*M≤a*M*(L+1)^(2*d) := by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm'
    omega
  refine ⟨y,ticks,z,?_,hy,hY,hCells,hz,hz'⟩
  unfold totalClockConstant
  rw [Nat.add_mul, Nat.add_mul]
  rw [Nat.add_mul] at hscan
  omega

end Patience.Orders.Query.RectangleSerialCoreRegTM2
