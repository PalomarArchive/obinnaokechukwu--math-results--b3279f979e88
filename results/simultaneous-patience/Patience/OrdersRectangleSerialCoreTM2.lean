module
public import Patience.OrdersRectangleSerialEncoding
public import Patience.OrdersSquareStackAux

/-! # A physical serial wrapper for the actual mixed-bank rectangle core
The parser, core and terminal serializer are linked by static bank
embeddings on one shared finite frame. The original serial input stack is
reused for output; an actual terminal label picks the payoff owner. The
core is not intercepted early: its literal halt is the transfer to the
serializer. No word is copied through a control label. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialCoreTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)
open RectangleSerialFieldTM2 (serial)
variable {B C O : Type} {Γ : B → Type} [DecidableEq B]
abbrev Register := Option Bool
abbrev Bank (B : Type) := Option B
abbrev Alphabet (Γ : B → Type) : Bank B → Type
  | none => Option Bool
  | some b => Γ b
abbrev Stacks (Γ : B → Type) := ∀ k : Bank B,List (Alphabet Γ k)
abbrev CoreStacks (Γ : B → Type) := ∀ k : B,List (Γ k)
abbrev RawLayout (Γ : B → Type) := Layout RectangleRawSimpleTM2.Alphabet Γ
abbrev CoreCfg (Γ : B → Type) (C : Type) := TM2.Cfg Γ C Register
abbrev CoreMachine (Γ : B → Type) (C : Type) := C → TM2.Stmt Γ C Register
inductive Phase (C O : Type)
  | parse (p : RectangleSerialInputTM2.Phase)
  | core (p : C)
  | serialize (o : O) (p : RectangleSerialOutputTM2.Phase Unit)
  | stop | invalid
abbrev Stmt (Γ : B → Type) (C O : Type) := TM2.Stmt (Alphabet Γ) (Phase C O) Register
abbrev Cfg (Γ : B → Type) (C O : Type) := TM2.Cfg (Alphabet Γ) (Phase C O) Register

def wrap (input : List (Option Bool)) (s : CoreStacks Γ) : Stacks Γ
  | none => input
  | some b => s b
def empty (input : List (Option Bool)) : Stacks Γ := wrap input (fun _ => [])
def parseSlot (e : RawLayout Γ) : RectangleSerialInputTM2.Bank → Bank B
  | none => none
  | some k => some (e.slot k)
def parseLayout (e : RawLayout Γ) : Layout RectangleSerialInputTM2.Alphabet (Alphabet Γ) :=
  ⟨⟨parseSlot e,by
    intro x y h
    cases x <;> cases y <;> simp_all [parseSlot]⟩,
    fun k => match k with | none => Equiv.refl _ | some k => e.symbols k⟩
def coreLayout : Layout Γ (Alphabet Γ) :=
  ⟨⟨some,fun _ _ h => Option.some.inj h⟩,fun _ => Equiv.refl _⟩

variable (outBank : O → B) (outSymbols : ∀ o : O, Γ (outBank o) ≃ Bool)
def outputSlot (o : O) : RectangleSerialOutputTM2.Bank Unit → Bank B
  | none => none
  | some _ => some (outBank o)
def outputLayout (o : O) : Layout (@RectangleSerialOutputTM2.Alphabet Unit) (Alphabet Γ) :=
  ⟨⟨outputSlot outBank o,by intro x y h;cases x <;> cases y <;> simp_all [outputSlot]⟩,
    fun k => match k with | none => Equiv.refl _ | some _ => (outSymbols o).symm⟩
def outputWord (o : O) (s : CoreStacks Γ) : List Bool := (s (outBank o)).map (outSymbols o)
def finalStacks (o : O) (s : CoreStacks Γ) : Stacks Γ :=
  wrap (serial (outputWord outBank outSymbols o s)) (update s (outBank o) [])

variable (e : RawLayout Γ) (start : C) (core : CoreMachine Γ C) (mode : C → Option O)
def finish (mode : C → Option O) (p : C) : Register → Phase C O :=
  fun _ => match mode p with | none => .invalid | some o => .serialize o (.seed ())
def machine : Phase C O → Stmt Γ C O
  | .parse p => relocate (parseLayout e) Phase.parse (fun _=>.core start) (RectangleSerialInputTM2.machine p)
  | .core p => relocate coreLayout Phase.core (finish mode p) (core p)
  | .serialize o p => relocate (outputLayout outBank outSymbols o) (Phase.serialize o)
      (fun _=>.stop) (RectangleSerialOutputTM2.machine p)
  | .stop | .invalid => .halt
def initial (w m n rank q i j : ℕ) : Cfg Γ C O :=
  ⟨some (.parse (.read (RectangleSerialInputTM2.front .rows))),none,
    empty (RectangleSerialInputTM2.wire w m n rank q i j)⟩
def coreCfg (s : CoreCfg Γ C) : Cfg Γ C O :=
  ⟨s.l.map Phase.core,s.var,wrap [] s.stk⟩

omit [DecidableEq B] in
theorem stack_calls (M : ℕ) (h : ∀ p, stackCalls (core p)≤M) (p : Phase C O) :
    stackCalls (machine outBank outSymbols e start core mode p)≤max 1 M := by
  cases p with
  | parse p => rw [machine,relocate_calls];exact (RectangleSerialInputTM2.stack_calls p).trans (le_max_left ..)
  | core p => rw [machine,relocate_calls];exact (h p).trans (le_max_right ..)
  | serialize o p => rw [machine,relocate_calls];exact (RectangleSerialOutputTM2.stack_calls p).trans (le_max_left ..)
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
    Ticks (TM2.step (machine outBank outSymbols e start core mode)) (12*w+12)
      (initial (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
      (coreCfg (O:=O) ⟨some start,none,s⟩) := by
  let st := RectangleSerialInputTM2.endBanks w m n rank q i j
  have hp := RectangleSerialInputTM2.parse w m n rank q i j
  have hs : Ticks (TM2.step RectangleSerialInputTM2.machine) 1
      ⟨some (.next (RectangleSerialInputTM2.front .columnIndex)),none,st⟩ ⟨none,none,st⟩ := ticks_one rfl
  have ht := ticks_join hp hs
  have h0 : Related (parseLayout e) Phase.parse (fun _=>Phase.core (O:=O) start)
      (RectangleSerialInputTM2.initial w m n rank q i j)
      (initial (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j) := ⟨rfl,rfl,parse_empty e _⟩
  obtain ⟨f,hF,hP,hFrame⟩ := halt_to_next (parseLayout e) Phase.parse (fun _=>Phase.core (O:=O) start)
    RectangleSerialInputTM2.machine (machine outBank outSymbols e start core mode) (fun _=>rfl) ht h0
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

private theorem core_active_step {p q : C} {v r : Register} {s t : CoreStacks Γ}
    (h : TM2.step core ⟨some p,v,s⟩=some ⟨some q,r,t⟩) :
    TM2.step (machine outBank outSymbols e start core mode) (coreCfg (O:=O) ⟨some p,v,s⟩)=
      some (coreCfg (O:=O) ⟨some q,r,t⟩) := by
  have hA := SquareStackAux.embed_aux coreLayout Phase.core (finish mode p) (core p) q v r
    (wrap [] s) (wrap [] t)
    (by rw [core_project,core_project]; exact Option.some.inj h)
    (by intro k hk;cases k with
        | none=>rfl
        | some b=>exact False.elim (hk b rfl))
  exact congrArg some hA

theorem core_prefix {a z : CoreCfg Γ C} {k : ℕ}
    (h : Ticks (TM2.step core) k a z) (hz : z.l≠none) :
    Ticks (TM2.step (machine outBank outSymbols e start core mode)) k (coreCfg (O:=O) a) (coreCfg (O:=O) z) := by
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
      | some q => exact .cons (core_active_step outBank outSymbols e start core mode h) (ih hz)

/-- Literal core halt moves control to the selected physical owner encoder,
with no change to its data bank. -/
theorem core_halt {p : C} {v r : Register} {s : CoreStacks Γ} {o : O}
    (h : TM2.step core ⟨some p,v,s⟩=some ⟨none,r,s⟩) (hm : mode p=some o) :
    Ticks (TM2.step (machine outBank outSymbols e start core mode)) 1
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

def outputView (o : O) (s : CoreStacks Γ) : RectangleSerialOutputTM2.Stacks Unit
  | none => []
  | some _ => outputWord outBank outSymbols o s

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

theorem serial_output (o : O) (s : CoreStacks Γ) (v : Register) :
    Ticks (TM2.step (machine outBank outSymbols e start core mode))
      (2*(outputWord outBank outSymbols o s).length+4)
      ⟨some (.serialize o (.seed ())),v,wrap [] s⟩
      ⟨none,none,finalStacks outBank outSymbols o s⟩ := by
  let b := outputView outBank outSymbols o s
  let z := RectangleSerialFieldTM2.set b (serial (outputWord outBank outSymbols o s)) () []
  have h := RectangleSerialOutputTM2.encode () b v rfl
  have he : Ticks (TM2.step RectangleSerialOutputTM2.machine) 1
      ⟨some .done,none,z⟩ ⟨none,none,z⟩ := ticks_one rfl
  have ht := ticks_join h he
  have h0 : Related (outputLayout outBank outSymbols o) (Phase.serialize o) (fun _=>Phase.stop (C:=C) (O:=O))
      (⟨some (.seed ()),v,b⟩ : RectangleSerialOutputTM2.Cfg Unit)
      (⟨some (.serialize o (.seed ())),v,wrap [] s⟩ : Cfg Γ C O) :=
    ⟨rfl,rfl,output_project outBank outSymbols o s⟩
  obtain ⟨f,hF,hP,hFrame⟩ := halt_to_next (outputLayout outBank outSymbols o) (Phase.serialize o)
    (fun _=>Phase.stop) RectangleSerialOutputTM2.machine (machine outBank outSymbols e start core mode)
    (fun _=>rfl) ht h0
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
  have stop : Ticks (TM2.step (machine outBank outSymbols e start core mode)) 1
      ⟨some .stop,none,finalStacks outBank outSymbols o s⟩
      ⟨none,none,finalStacks outBank outSymbols o s⟩ := ticks_one rfl
  have hG := ticks_join hF stop
  exact hG

theorem final_serial (o : O) (s : CoreStacks Γ) :
    finalStacks outBank outSymbols o s none=serial (outputWord outBank outSymbols o s) := rfl
theorem final_owner_empty (o : O) (s : CoreStacks Γ) :
    finalStacks outBank outSymbols o s (some (outBank o))=[] := Function.update_self _ _ _
theorem final_other (o : O) (s : CoreStacks Γ) (k : B) (hn : k≠outBank o) :
    finalStacks outBank outSymbols o s (some k)=s k := Function.update_of_ne hn _ _

/-- Exact single actual shared-bank execution from serial input right through
the core's true terminal output mode and standard serial output halt. -/
theorem encoded_full (w m n rank q i j k : ℕ) (s t : CoreStacks Γ) (p : C)
    (v r : Register) (o : O)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk)
    (hRest : ∀ b, (∀ x,b≠e.slot x) → s b=[])
    (hCore : Ticks (TM2.step core) k ⟨some start,none,s⟩ ⟨some p,v,t⟩)
    (hHalt : TM2.step core ⟨some p,v,t⟩=some ⟨none,r,t⟩)
    (hMode : mode p=some o) :
    Ticks (TM2.step (machine outBank outSymbols e start core mode))
      (12*w+12+k+1+(2*(outputWord outBank outSymbols o t).length+4))
      (initial (Γ:=Γ) (C:=C) (O:=O) w m n rank q i j)
      ⟨none,none,finalStacks outBank outSymbols o t⟩ := by
  exact ticks_join (ticks_join (ticks_join
    (parse_prefix outBank outSymbols e start core mode w m n rank q i j s hRaw hRest)
    (core_prefix outBank outSymbols e start core mode hCore (by simp)))
    (core_halt outBank outSymbols e start core mode hHalt hMode))
    (serial_output outBank outSymbols e start core mode o t r)

end Patience.Orders.Query.RectangleSerialCoreTM2
