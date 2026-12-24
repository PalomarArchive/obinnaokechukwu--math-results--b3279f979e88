module
public import Patience.OrdersPreparedHeadInputsTM2
public import Patience.OrdersFactorAnswerCleanTM2
public import Patience.OrdersTensorNumericRearmTM2
public import Patience.OrdersStackTailLinker
public import Patience.OrdersRecipePreparedSingleRead

/-! # Complete standard prepared tensor read
Each actual FIFO record is parsed and divided, its genuine factor sign is
computed and physically consumed into the finite sign accumulator, and the
actual numeric tail is rearmed. The final empty parser terminates the same
physical read. No unbounded source-state data appears in the finite control.
-/
@[expose] public section
namespace Patience.Orders.Query.PreparedTensorReadTM2
open Turing Patience.Orders.Binary Patience.Orders.FieldSearch Patience.Orders StackLinker StackRegisterLinker StackActiveLinker StackTailLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Symbol := TensorStreamMachine.Symbol
abbrev Tag := FactorDispatchMachine.Tag
abbrev Register := Option (PreparedHeadInputsTM2.Register ⊕ (FactorAnswerCleanTM2.Register ⊕ (TensorNumericRearmTM2.Register ⊕ Bool)))
inductive Bank | input (b : PreparedHeadInputsTM2.Bank) | factor (b : FactorAnswerCleanTM2.Bank)
deriving DecidableEq, Fintype
def Alphabet : Bank → Type
  | .input b => PreparedHeadInputsTM2.Alphabet b | .factor b => FactorAnswerCleanTM2.Alphabet b
abbrev Stacks := ∀ b,List (Alphabet b)
inductive Phase | parse (acc : Bool) (p : PreparedHeadInputsTM2.Phase) | factor (acc : Bool) (p : FactorAnswerCleanTM2.Phase)
  | rearmEntry (acc : Bool) | rearm (acc : Bool) (p : TensorNumericRearmTM2.Phase)
  | done (b : Bool) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def headReg : RegisterView PreparedHeadInputsTM2.Register Register :=
  ⟨fun | some (.inl v) => v | _ => (none,none),fun v => some (.inl v),fun _ => rfl⟩
def factorReg : RegisterView FactorAnswerCleanTM2.Register Register :=
  ⟨fun | some (.inr (.inl v)) => v | _ => none,fun v => some (.inr (.inl v)),fun _ => rfl⟩
def rearmReg : RegisterView TensorNumericRearmTM2.Register Register :=
  ⟨fun | some (.inr (.inr (.inl v))) => v | _ => none,fun v => some (.inr (.inr (.inl v))),fun _ => rfl⟩
def factorSlot : FactorAnswerCleanTM2.Bank → Bank
  | .prep .degree => .input .degree
  | .prep .left => .input (.radix (.payload true))
  | .prep .right => .input (.radix (.payload false))
  | b => .factor b
def inputLayout : Layout PreparedHeadInputsTM2.Alphabet Alphabet :=
  ⟨⟨Bank.input,fun _ _ h => Bank.input.inj h⟩,fun _ => Equiv.refl _⟩
def factorLayout : Layout FactorAnswerCleanTM2.Alphabet Alphabet :=
  ⟨⟨factorSlot,by intro a b h;cases a <;> cases b <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp_all [factorSlot]⟩,
    fun k=>by cases k with | prep b => cases b <;> rfl | _ => rfl⟩
def rearmSlot (b : TensorNumericRearmTM2.Bank) : Bank := .input (.radix b)
def rearmLayout : Layout TensorNumericRearmTM2.Alphabet Alphabet :=
  ⟨⟨rearmSlot,by intro a b h;exact PreparedHeadInputsTM2.Bank.radix.inj (Bank.input.inj h)⟩,fun _ => Equiv.refl Bool⟩

noncomputable def factorDone : FactorAnswerCleanTM2.Phase → Bool
  | .inl _ => false | .inr i => decide (i.val=FactorAnswerCleanTM2.inventory.length)
def inputStop : PreparedHeadInputsTM2.Phase → Prop
  | .radix _ .done | .exhausted => True | _ => False
noncomputable def machine : Phase → Stmt
  | .parse a (.radix t .done) =>
    .load (fun _ => factorReg.put (FactorEvalTM2.prepReg.put none)) (.goto (fun _ => .factor a (.inl (.prep (.route t)))))
  | .parse a .exhausted => .goto (fun _ => .done a)
  | .parse a p => relocate inputLayout (Phase.parse a) (fun _ => .invalid) (liftStmt headReg (PreparedHeadInputsTM2.machine p))
  | .factor a p =>
    if factorDone p then
      .pop (.factor .out) (fun _ v => v.map (fun b => .inr (.inr (.inr b))))
        (.goto (fun | some (.inr (.inr (.inr b))) => .rearmEntry (a==b) | _ => .invalid))
    else relocate factorLayout (Phase.factor a) (fun _ => .invalid) (liftStmt factorReg (FactorAnswerCleanTM2.machine p))
  | .rearmEntry a => .load (fun _ => rearmReg.put none) (.goto (fun _ => .rearm a (TensorNumericRearmTM2.trimEntry true)))
  | .rearm a .done => .load (fun _ => headReg.put (none,none)) (.goto (fun _ => .parse a (.parse .readTag)))
  | .rearm a p => relocate rearmLayout (Phase.rearm a) (fun _ => .invalid) (liftStmt rearmReg (TensorNumericRearmTM2.machine p))
  | .done _ | .invalid => .halt

def owned (s : ∀ b,List (PreparedHeadInputsTM2.Alphabet b)) : Stacks
  | .input b => s b | .factor _ => []
def ready (a : Bool) (src : List Symbol) (x y : List Bool) : Cfg :=
  ⟨some (.parse a (.parse .readTag)),headReg.put (none,none),owned (PreparedHeadInputsTM2.start src x y none).stk⟩
def start (src : List Symbol) (x y : List Bool) : Cfg := ready true src x y
noncomputable def headPrice (w : ℕ) (f : Factor) : ℕ :=
  TensorStreamMachine.transferPrice w f+44*w^2+96*w+28+
    FactorAnswerCleanTM2.price w f+TensorNumericRearmTM2.price w+4
noncomputable def readPrice (w : ℕ) (fs : List Factor) : ℕ :=
  ((fs.map (headPrice w)).sum)+3

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | parse a p =>
    cases p with
    | exhausted | invalid => exact Nat.zero_le _
    | parse p =>
      change stackCalls (relocate inputLayout (Phase.parse a) (fun _ => .invalid) (liftStmt headReg (PreparedHeadInputsTM2.machine (.parse p))))≤4
      rw [relocate_calls,lift_calls];exact (PreparedHeadInputsTM2.stack_calls _).trans (by decide)
    | entry t =>
      change stackCalls (relocate inputLayout (Phase.parse a) (fun _ => .invalid) (liftStmt headReg (PreparedHeadInputsTM2.machine (.entry t))))≤4
      rw [relocate_calls,lift_calls];exact (PreparedHeadInputsTM2.stack_calls _).trans (by decide)
    | radix t p =>
      cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate inputLayout (Phase.parse a) (fun _ => .invalid) (liftStmt headReg (PreparedHeadInputsTM2.machine (.radix t _))))≤4;rw [relocate_calls,lift_calls];exact (PreparedHeadInputsTM2.stack_calls _).trans (by decide))
  | factor a p => simp only [machine];split
                  · exact (by decide : 1≤4)
                  · rw [relocate_calls,lift_calls];exact FactorAnswerCleanTM2.stack_calls p
  | rearm a p =>
    cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate rearmLayout (Phase.rearm a) (fun _ => .invalid) (liftStmt rearmReg (TensorNumericRearmTM2.machine _)))≤4;rw [relocate_calls,lift_calls];exact (TensorNumericRearmTM2.stack_calls _).trans (by decide))
  | _ => exact Nat.zero_le _

private theorem input_code (a : Bool) (q : PreparedHeadInputsTM2.Phase) (v : Register)
    (s : ∀ b,List (PreparedHeadInputsTM2.Alphabet b))
    (u : TM2.Cfg PreparedHeadInputsTM2.Alphabet PreparedHeadInputsTM2.Phase Register)
    {l : ℕ} {z : TM2.Cfg PreparedHeadInputsTM2.Alphabet PreparedHeadInputsTM2.Phase Register}
    (h : TM2.step (liftStmt headReg ∘ PreparedHeadInputsTM2.machine) ⟨some q,v,s⟩=some u)
    (ht : Ticks (TM2.step (liftStmt headReg ∘ PreparedHeadInputsTM2.machine)) l u z)
    (hz : ∃ p,z.l=some p ∧ inputStop p) :
    machine (.parse a q)=relocate inputLayout (Phase.parse a) (fun _ => .invalid) (liftStmt headReg (PreparedHeadInputsTM2.machine q)) := by
  have impossible (hu : u.l=none) : False := by
    cases ht with
    | nil _ => obtain ⟨p,hp,_⟩ := hz;rw [hu] at hp;cases hp
    | cons h _ =>
      rcases u with ⟨p,v,s⟩;change p=none at hu;subst p;cases h
  cases q with
  | exhausted => exact False.elim (impossible (by rw [←Option.some.inj h];rfl))
  | radix t p =>
    cases p with
    | done =>
      have hu : u.l=some .invalid := by rw [←Option.some.inj h];rfl
      exfalso
      cases ht with
      | nil _ => obtain ⟨p,hp,hs⟩ := hz;rw [hu] at hp;cases hp;exact hs
      | @cons n _ mid z hm hm' =>
        have hmid : mid.l=none := by
          rcases u with ⟨p,v,s⟩;change p=some .invalid at hu;subst p
          rw [←Option.some.inj hm];rfl
        cases hm' with
        | nil _ => obtain ⟨p,hp,_⟩ := hz;rw [hmid] at hp;cases hp
        | cons h' _ =>
          rcases mid with ⟨p,v,s⟩;change p=none at hmid;subst p;cases h'
    | _ => rfl
  | _ => rfl

private theorem factor_code (a : Bool) (q : FactorAnswerCleanTM2.Phase) (v : Register)
    (s : FactorAnswerCleanTM2.Stacks) (u : TM2.Cfg FactorAnswerCleanTM2.Alphabet FactorAnswerCleanTM2.Phase Register)
    (h : TM2.step (liftStmt factorReg ∘ FactorAnswerCleanTM2.machine) ⟨some q,v,s⟩=some u) (hu : u.l≠none) :
    machine (.factor a q)=relocate factorLayout (Phase.factor a) (fun _ => .invalid) (liftStmt factorReg (FactorAnswerCleanTM2.machine q)) := by
  by_cases he : factorDone q=true
  · have hq : q=FactorAnswerCleanTM2.finish := by
      cases q with
      | inl p => cases he
      | inr i => simp [factorDone] at he;congr 1;exact Fin.ext he
    subst q
    have hh : FactorAnswerCleanTM2.machine FactorAnswerCleanTM2.finish=.halt := by
      simp [FactorAnswerCleanTM2.machine,FactorAnswerCleanTM2.finish,EvalDrainTM2.machine]
    have hu' : u.l=none := by rw [←Option.some.inj h];simp [hh,liftStmt,TM2.stepAux]
    exact False.elim (hu hu')
  · simp [machine,he]
private theorem rearm_code (a : Bool) (q : TensorNumericRearmTM2.Phase) (v : Register)
    (s : TensorNumericRearmTM2.Bank → List Bool) (u : TM2.Cfg TensorNumericRearmTM2.Alphabet TensorNumericRearmTM2.Phase Register)
    (h : TM2.step (liftStmt rearmReg ∘ TensorNumericRearmTM2.machine) ⟨some q,v,s⟩=some u) (hu : u.l≠none) :
    machine (.rearm a q)=relocate rearmLayout (Phase.rearm a) (fun _ => .invalid) (liftStmt rearmReg (TensorNumericRearmTM2.machine q)) := by
  cases q with
  | done =>
    have he : u.l=none := by rw [←Option.some.inj h];rfl
    exact False.elim (hu he)
  | _ => rfl

private theorem initial_related (a : Bool) (src : List Symbol) (x y : List Bool) :
    Related inputLayout (Phase.parse a) (fun _ => .invalid)
      (liftCfg headReg (PreparedHeadInputsTM2.start src x y none)) (ready a src x y) := by
  refine ⟨rfl,rfl,?_⟩
  funext j
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem parse_frame {a : Bool} {src : List Symbol} {x y : List Bool}
    {p : PreparedHeadInputsTM2.Phase} {v : PreparedHeadInputsTM2.Register}
    {t : ∀ b,List (PreparedHeadInputsTM2.Alphabet b)} {n : ℕ}
    (h : Ticks (TM2.step PreparedHeadInputsTM2.machine) n (PreparedHeadInputsTM2.start src x y none) ⟨some p,v,t⟩)
    (hp : inputStop p) :
    Ticks (TM2.step machine) n (ready a src x y) ⟨some (.parse a p),headReg.put v,owned t⟩ := by
  have h' := lift_run headReg PreparedHeadInputsTM2.machine h
  obtain ⟨⟨q,z,s⟩,e,hr,hf⟩ := relocate_tail inputLayout (Phase.parse a) (fun _ => .invalid)
    (liftStmt headReg ∘ PreparedHeadInputsTM2.machine) machine inputStop (input_code a) h'
    (by exact ⟨p,rfl,hp⟩) (initial_related a src x y)
  obtain ⟨hq,hz,hs⟩ := hr
  change q=some (.parse a p) at hq
  change z=headReg.put v at hz
  subst q
  subst z
  have es : s=owned t := by
    funext b
    cases b with
    | input b =>
      have h := congrFun hs b
      change List.map id (s (.input b))=t b at h
      rwa [List.map_id_fun] at h
    | factor b => exact hf _ (by intro j;exact Bank.noConfusion)
  rwa [es] at e

private theorem factor_initial_project (f : Factor) (src : List Symbol) (d : List Bool)
    (a b : DivisionMachine.Config) (x y : List Bool) :
    project factorLayout (owned (PreparedHeadInputsTM2.owned src (FactorDispatchMachine.degree f)
      (RadixFactorHeadInputsTM2.owned [] [] d a b [] x y)))=(FactorAnswerCleanTM2.input f x y none).stk := by
  funext b
  cases b with
  | prep b => cases b <;> first | rfl | (change List.map id _=_;rw [List.map_id_fun];rfl)
  | field b => rfl
  | out => rfl

def tailFrame (src : List Symbol) (d : List Bool) (a b : DivisionMachine.Config) : Stacks :=
  owned (PreparedHeadInputsTM2.owned src [] (RadixFactorHeadInputsTM2.owned [] [] d a b [] [] []))
def answerFrame (src : List Symbol) (d : List Bool) (a b : DivisionMachine.Config) (r : Bool) : Stacks
  | .factor .out => [r]
  | j => tailFrame src d a b j

private theorem clean_frame {f : Factor} {src : List Symbol} {d : List Bool}
    {a b : DivisionMachine.Config} {x y : List Bool} {s : Stacks}
    {t : FactorAnswerCleanTM2.Stacks} {r : Bool}
    (hp : project factorLayout s=t) (ho : t .out=[r]) (he : ∀ k,k≠.out → t k=[])
    (hf : ∀ k,(∀ j,k≠factorLayout.slot j) →
      s k=owned (PreparedHeadInputsTM2.owned src (FactorDispatchMachine.degree f)
        (RadixFactorHeadInputsTM2.owned [] [] d a b [] x y)) k) :
    s=answerFrame src d a b r := by
  have hempty (k : FactorAnswerCleanTM2.Bank) (hk : k≠.out) : s (factorSlot k)=[] := by
    have h := congrFun hp k
    simp only [he k hk] at h
    exact List.map_eq_nil_iff.mp h
  have hout := congrFun hp FactorEvalTM2.Bank.out
  rw [ho] at hout
  change List.map id (s (.factor .out))=[r] at hout
  rw [List.map_id_fun] at hout
  funext k
  cases k with
  | input k =>
    cases k with
    | source => exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot])
    | degree => exact hempty (.prep .degree) (by decide)
    | radix k =>
      cases k
      case payload side =>
        cases side
        · exact hempty (.prep .right) (by decide)
        · exact hempty (.prep .left) (by decide)
      all_goals
        first
        | exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot])
        | (rename_i side;cases side <;> exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot]))
        | (rename_i side k;cases side <;> cases k <;> exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot]))
  | factor k =>
    cases k with
    | out => exact hout
    | field k => exact hempty (.field k) (by simp)
    | prep k =>
      cases k
      case degree => exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot])
      case left => exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot])
      case right => exact hf _ (by intro j;cases j <;> (try cases_type FactorDispatchInputsTM2.Bank) <;> simp [factorLayout,factorSlot])
      case fixedOut => exact hempty (.prep .fixedOut) (by decide)
      case decode k => exact hempty (.prep (.decode k)) (by simp)

private theorem retire_answer (src : List Symbol) (d : List Bool) (a b : DivisionMachine.Config) (r : Bool) :
    Function.update (answerFrame src d a b r) (.factor .out) []=tailFrame src d a b := by
  funext j
  cases j with
  | input b => simp [Function.update,answerFrame,tailFrame]
  | factor b => cases b <;> simp [Function.update,answerFrame,tailFrame,owned]

theorem encoded_head {w : ℕ} (hw : 3<2^w) (f : Factor) (fs : List Factor) (hF : width (f::fs)<2^w)
    (i j : Fin (width (f::fs))) (acc : Bool) :
    let d := width fs
    let li : Fin (size f) := ⟨i.val/d,(Nat.div_lt_iff_lt_mul (width_pos fs)).mpr i.isLt⟩
    let lj : Fin (size f) := ⟨j.val/d,(Nat.div_lt_iff_lt_mul (width_pos fs)).mpr j.isLt⟩
    ∃ k≤headPrice w f,
      Ticks (TM2.step machine) k (ready acc (TensorStreamMachine.prepared w (f::fs)) (bits w i.val) (bits w j.val))
        (ready (acc==factorBit f li lj) (TensorStreamMachine.prepared w fs) (bits w (i.val%d)) (bits w (j.val%d))) := by
  intro d li lj
  let I := bits w i.val
  let J := bits w j.val
  let D := bits (w+1) d
  let src := TensorStreamMachine.prepared w fs
  let A := TensorNumericRearmTM2.terminal (bits (w+1) (i.val%d))
  let B := TensorNumericRearmTM2.terminal (bits (w+1) (j.val%d))
  let X := bits w li.val
  let Y := bits w lj.val
  let t := FactorDispatchMachine.tag f
  let r := factorBit f li lj
  let p := owned (PreparedHeadInputsTM2.owned src (FactorDispatchMachine.degree f)
      (RadixFactorHeadInputsTM2.owned [] [] D A B [] X Y))
  have hi : li.val<2^w := (Nat.div_le_self i.val d).trans_lt (i.isLt.trans hF)
  have hj : lj.val<2^w := (Nat.div_le_self j.val d).trans_lt (j.isLt.trans hF)
  have hri : i.val%d<2^w := (Nat.mod_le _ _).trans_lt (i.isLt.trans hF)
  have hrj : j.val%d<2^w := (Nat.mod_le _ _).trans_lt (j.isLt.trans hF)
  obtain ⟨k,hk,e⟩ := PreparedHeadInputsTM2.encoded_headInputs f fs hF i j none
  have h₁ := parse_frame (a:=acc) e trivial
  change Ticks (TM2.step machine) k _ ⟨some (.parse acc (.radix t .done)),headReg.put (PreparedHeadInputsTM2.radixReg.put none),p⟩ at h₁
  have seed : TM2.step machine ⟨some (.parse acc (.radix t .done)),headReg.put (PreparedHeadInputsTM2.radixReg.put none),p⟩ =
      some ⟨some (.factor acc (.inl (.prep (.route t)))),factorReg.put (FactorEvalTM2.prepReg.put none),p⟩ := rfl
  obtain ⟨l,hl,z,s,f₁,ho,he⟩ := FactorAnswerCleanTM2.encoded_clean hw f li lj hi hj none
  have f₂ := lift_run factorReg FactorAnswerCleanTM2.machine f₁
  obtain ⟨⟨q,z',s'⟩,g,hp,hf⟩ := relocate_active factorLayout (Phase.factor acc) (fun _ => .invalid)
    (liftStmt factorReg ∘ FactorAnswerCleanTM2.machine) machine (factor_code acc) f₂ (by simp [liftCfg])
    (b := ⟨some (.factor acc (.inl (.prep (.route t)))),factorReg.put (FactorEvalTM2.prepReg.put none),p⟩) (by
      exact ⟨rfl,rfl,factor_initial_project f src D A B X Y⟩)
  obtain ⟨hq,hpz,hps⟩ := hp
  change q=some (.factor acc FactorAnswerCleanTM2.finish) at hq
  subst q
  have es : s'=answerFrame src D A B r :=
    clean_frame (f:=f) hps ho he hf
  rw [es] at g
  have hpop : TM2.step machine ⟨some (.factor acc FactorAnswerCleanTM2.finish),z',answerFrame src D A B r⟩ =
      some ⟨some (.rearmEntry (acc==r)),some (.inr (.inr (.inr r))),tailFrame src D A B⟩ := by
    simp [TM2.step,machine,factorDone,FactorAnswerCleanTM2.finish,TM2.stepAux,answerFrame]
    exact ⟨rfl,rfl,retire_answer src D A B r⟩
  have hseed : TM2.step machine ⟨some (.rearmEntry (acc==r)),some (.inr (.inr (.inr r))),tailFrame src D A B⟩ =
      some ⟨some (.rearm (acc==r) (TensorNumericRearmTM2.trimEntry true)),rearmReg.put none,tailFrame src D A B⟩ := rfl
  obtain ⟨m,hm,z₂,g₂⟩ := TensorNumericRearmTM2.encoded_rearm (d:=d) hri hrj none
  have g₃ := lift_run rearmReg TensorNumericRearmTM2.machine g₂
  obtain ⟨⟨q,z₃,s₂⟩,g₄,hp₂,hf₂⟩ := relocate_active rearmLayout (Phase.rearm (acc==r)) (fun _ => .invalid)
    (liftStmt rearmReg ∘ TensorNumericRearmTM2.machine) machine (rearm_code (acc==r)) g₃ (by simp [liftCfg])
    (b := ⟨some (.rearm (acc==r) (TensorNumericRearmTM2.trimEntry true)),rearmReg.put none,tailFrame src D A B⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id_fun];rfl)
  obtain ⟨hq₂,hpz₂,hps₂⟩ := hp₂
  change q=some (.rearm (acc==r) .done) at hq₂
  subst q
  let S := owned (PreparedHeadInputsTM2.start src (bits w (i.val%d)) (bits w (j.val%d)) none).stk
  have es₂ : s₂=S := by
    funext j
    cases j with
    | factor b => exact hf₂ _ (by intro k;exact Bank.noConfusion)
    | input b =>
      cases b with
      | source => exact hf₂ _ (by intro k;exact fun h=>PreparedHeadInputsTM2.Bank.noConfusion (Bank.input.inj h))
      | degree => exact hf₂ _ (by intro k;exact fun h=>PreparedHeadInputsTM2.Bank.noConfusion (Bank.input.inj h))
      | radix k =>
        have h := congrFun hps₂ k
        change List.map id (s₂ (.input (.radix k)))=_ at h
        rwa [List.map_id_fun] at h
  rw [es₂] at g₄
  have last : TM2.step machine ⟨some (.rearm (acc==r) .done),z₃,S⟩ = some (ready (acc==r) src (bits w (i.val%d)) (bits w (j.val%d))) := rfl
  exact ⟨k+1+l+1+1+m+1,by unfold headPrice;omega,
    ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one seed)) g) (ticks_one hpop)) (ticks_one hseed)) g₄) (ticks_one last)⟩


def ended (b : Bool) (x y : List Bool) : Cfg :=
  ⟨some (.done b),headReg.put (none,none),owned (PreparedHeadInputsTM2.start [] x y none).stk⟩

theorem encoded_empty (a : Bool) (x y : List Bool) :
    Ticks (TM2.step machine) 3 (ready a [] x y) (ended a x y) := by
  have e := parse_frame (a:=a) (PreparedHeadInputsTM2.empty_stream x y none) trivial
  exact ticks_join e (ticks_one rfl)

private theorem parity_assoc (a b c : Bool) : ((a==b)==c)=(a==(b==c)) := by cases a <;> cases b <;> cases c <;> rfl

theorem encoded_read_aux {w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (i j : Fin (width fs)) (a : Bool) :
    ∃ k≤readPrice w fs,
      Ticks (TM2.step machine) k (ready a (TensorStreamMachine.prepared w fs) (bits w i.val) (bits w j.val))
        (ended (a==tensor fs i j) (bits w (RecipePreparedSingleRead.finishedLeft fs i.val))
          (bits w (RecipePreparedSingleRead.finishedLeft fs j.val))) := by
  induction fs generalizing a with
  | nil =>
    refine ⟨3,by simp [readPrice],?_⟩
    simpa [TensorStreamMachine.prepared,tensor,RecipePreparedSingleRead.finishedLeft] using encoded_empty a (bits w i.val) (bits w j.val)
  | cons f fs ih =>
    let d := width fs
    let li : Fin (size f) := ⟨i.val/d,(Nat.div_lt_iff_lt_mul (width_pos fs)).mpr i.isLt⟩
    let lj : Fin (size f) := ⟨j.val/d,(Nat.div_lt_iff_lt_mul (width_pos fs)).mpr j.isLt⟩
    let ri : Fin (width fs) := ⟨i.val%d,Nat.mod_lt _ (width_pos fs)⟩
    let rj : Fin (width fs) := ⟨j.val%d,Nat.mod_lt _ (width_pos fs)⟩
    let b := factorBit f li lj
    have hd : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hF
    obtain ⟨k,hk,e⟩ := encoded_head hw f fs hF i j a
    change Ticks (TM2.step machine) k _ (ready (a==b) (TensorStreamMachine.prepared w fs) (bits w ri.val) (bits w rj.val)) at e
    obtain ⟨l,hl,g⟩ := ih hd ri rj (a==b)
    have ht : tensor (f::fs) i j=(b==tensor fs ri rj) := rfl
    refine ⟨k+l,?_,?_⟩
    · simp only [readPrice,List.map_cons,List.sum_cons] at hl ⊢
      omega
    · have out := ticks_join e g
      rw [parity_assoc,←ht] at out
      exact out

theorem finishedLeft_zero (fs : List Factor) (i : ℕ) (hi : i<width fs) :
    RecipePreparedSingleRead.finishedLeft fs i=0 := by
  induction fs generalizing i with
  | nil => exact Nat.lt_one_iff.mp hi
  | cons f fs ih => exact ih _ (Nat.mod_lt _ (width_pos fs))

theorem encoded_read {w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (i j : Fin (width fs)) :
    ∃ k≤readPrice w fs,
      Ticks (TM2.step machine) k (start (TensorStreamMachine.prepared w fs) (bits w i.val) (bits w j.val))
        (ended (oracle fs i.val j.val) (bits w 0) (bits w 0)) := by
  obtain ⟨k,hk,e⟩ := encoded_read_aux hw fs hF i j true
  rw [finishedLeft_zero fs i.val i.isLt,finishedLeft_zero fs j.val j.isLt] at e
  rw [oracle_on fs i j]
  have h : (true==tensor fs i j)=tensor fs i j := by cases tensor fs i j <;> rfl
  rw [h] at e
  exact ⟨k,hk,e⟩

end Patience.Orders.Query.PreparedTensorReadTM2
