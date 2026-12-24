module
public import Patience.OrdersFactorDispatchInputsTM2
public import Patience.OrdersFullFieldCleanTM2
public import Patience.OrdersStackActiveLinker

/-! # True standard factor evaluation, including the actual field sign.
All decoder trit and original unary degree banks are passed by owner alias.
The Paley output is emitted by an actual peek and subsequent push; the
field-owned answer remains for physical retirement. -/
@[expose] public section
namespace Patience.Orders.Query.FactorEvalTM2
open Turing Patience.Orders.Binary Patience.Orders.FieldSearch Patience.Orders StackLinker StackRegisterLinker StackActiveLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option (FactorDispatchInputsTM2.Register ⊕ (FullFieldCleanTM2.Register ⊕ Bool))
abbrev Tag := FactorDispatchMachine.Tag
inductive Bank | prep (b : FactorDispatchInputsTM2.Bank) | field (b : FullFieldTM2.Bank) | out
deriving DecidableEq, Fintype
def Alphabet : Bank → Type
  | .prep b => FactorDispatchInputsTM2.Alphabet b | .field b => FullFieldTM2.Alphabet b | .out => Bool
inductive Phase | prep (p : FactorDispatchInputsTM2.Phase) | field (p : FullFieldCleanTM2.Phase)
  | emit (b : Bool) | done | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def prepReg : RegisterView FactorDispatchInputsTM2.Register Register :=
  ⟨fun | some (.inl v) => v | _ => none,fun v => some (.inl v),fun _ => rfl⟩
def fieldReg : RegisterView FullFieldCleanTM2.Register Register :=
  ⟨fun | some (.inr (.inl v)) => v | _ => none,fun v => some (.inr (.inl v)),fun _ => rfl⟩
def prepSlot : FactorDispatchInputsTM2.Bank → Bank
  | .fixedOut => .out | b => .prep b
def fieldSlot : FullFieldTM2.Bank → Bank
  | .mdl .degree => .prep .degree
  | .dif .left => .prep (.decode (.decoder false .out))
  | .dif .right => .prep (.decode (.decoder true .out))
  | b => .field b
def prepLayout : Layout FactorDispatchInputsTM2.Alphabet Alphabet :=
  ⟨⟨prepSlot,by intro a b h;cases a <;> cases b <;> simp_all [prepSlot]⟩,fun k=>by cases k <;> rfl⟩
def fieldLayout : Layout FullFieldTM2.Alphabet Alphabet :=
  ⟨⟨fieldSlot,by
    intro a b h;cases a <;> cases b <;>
      (try cases_type FullFieldTM2.M) <;> (try cases_type FullFieldTM2.M) <;>
      (try cases_type FullFieldTM2.D) <;> (try cases_type FullFieldTM2.D) <;> simp_all [fieldSlot]⟩,
    fun k => by cases k with
      | mdl b => cases b <;> rfl
      | dif b => cases b <;> rfl
      | _ => rfl⟩
def fieldEntry (l r : Bool) : FullFieldCleanTM2.Phase :=
  .inl (FullFieldMachine.control (FullFieldMachine.start []
    (if l then some [] else none) (if r then some [] else none)))
noncomputable def fieldDone : FullFieldCleanTM2.Phase → Bool
  | .inl _ => false | .inr i => decide (i.val=FullFieldCleanTM2.inventory.length)
noncomputable def machine : Phase → Stmt
  | .prep .fixedDone => .goto (fun _ => .done)
  | .prep (.decode (.done l r)) => .load (fun _ => fieldReg.put none) (.goto (fun _ => .field (fieldEntry l r)))
  | .prep p => relocate prepLayout Phase.prep (fun _ => .invalid) (liftStmt prepReg (FactorDispatchInputsTM2.machine p))
  | .field p =>
    if fieldDone p then
      .peek (.field .out) (fun _ x => x.map (fun b => .inr (.inr b)))
        (.goto (fun | some (.inr (.inr b)) => .emit b | _ => .invalid))
    else relocate fieldLayout Phase.field (fun _ => .invalid) (liftStmt fieldReg (FullFieldCleanTM2.machine p))
  | .emit b => .push .out (fun _ => b) (.goto (fun _ => .done))
  | .done | .invalid => .halt

def owned (s : (k : FactorDispatchInputsTM2.Bank) → List (FactorDispatchInputsTM2.Alphabet k)) :
    (k : Bank) → List (Alphabet k)
  | .prep b => s b | .out => s .fixedOut | .field _ => []
def start (t : Tag) (d : List Unit) (x y : List Bool) (v : FactorDispatchInputsTM2.Register) : Cfg :=
  ⟨some (.prep (.route t)),prepReg.put v,owned (FactorDispatchInputsTM2.owned d x y [])⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | prep p =>
    cases p with
    | fixedDone | invalid => exact Nat.zero_le _
    | route t => change stackCalls (relocate prepLayout Phase.prep (fun _ => .invalid) (liftStmt prepReg (FactorDispatchInputsTM2.machine (.route t))))≤4
                 rw [relocate_calls,lift_calls];exact (FactorDispatchInputsTM2.stack_calls _).trans (by decide)
    | fixed p => change stackCalls (relocate prepLayout Phase.prep (fun _ => .invalid) (liftStmt prepReg (FactorDispatchInputsTM2.machine (.fixed p))))≤4
                 rw [relocate_calls,lift_calls];exact (FactorDispatchInputsTM2.stack_calls _).trans (by decide)
    | decode p =>
      cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate prepLayout Phase.prep (fun _ => .invalid) (liftStmt prepReg (FactorDispatchInputsTM2.machine (.decode _))))≤4;rw [relocate_calls,lift_calls];exact (FactorDispatchInputsTM2.stack_calls _).trans (by decide))
  | field p => simp only [machine];split
               · exact (by decide : 1≤4)
               · rw [relocate_calls,lift_calls];exact FullFieldCleanTM2.stack_calls p
  | _ => first | exact Nat.zero_le _ | exact (by decide : 1≤4)

private theorem prep_code (q : FactorDispatchInputsTM2.Phase) (v : Register)
    (s : (k : FactorDispatchInputsTM2.Bank) → List (FactorDispatchInputsTM2.Alphabet k))
    (u : TM2.Cfg FactorDispatchInputsTM2.Alphabet FactorDispatchInputsTM2.Phase Register)
    (h : TM2.step (liftStmt prepReg ∘ FactorDispatchInputsTM2.machine) ⟨some q,v,s⟩=some u) (hu : u.l≠none) :
    machine (.prep q)=relocate prepLayout Phase.prep (fun _ => .invalid) (liftStmt prepReg (FactorDispatchInputsTM2.machine q)) := by
  cases q with
  | fixedDone =>
    have he : u.l=none := by rw [←Option.some.inj h];rfl
    exact False.elim (hu he)
  | decode p =>
    cases p with
    | done a b =>
      have he : u.l=none := by rw [←Option.some.inj h];rfl
      exact False.elim (hu he)
    | _ => rfl
  | _ => rfl

private theorem field_code (q : FullFieldCleanTM2.Phase) (v : Register)
    (s : FullFieldTM2.Stacks) (u : TM2.Cfg FullFieldTM2.Alphabet FullFieldCleanTM2.Phase Register)
    (h : TM2.step (liftStmt fieldReg ∘ FullFieldCleanTM2.machine) ⟨some q,v,s⟩=some u) (hu : u.l≠none) :
    machine (.field q)=relocate fieldLayout Phase.field (fun _ => .invalid) (liftStmt fieldReg (FullFieldCleanTM2.machine q)) := by
  by_cases he : fieldDone q=true
  · have hq : q=FullFieldCleanTM2.finish := by
      cases q with
      | inl p => cases he
      | inr i => simp [fieldDone] at he;congr 1;exact Fin.ext he
    subst q
    have hh : FullFieldCleanTM2.machine FullFieldCleanTM2.finish=.halt := by
      simp [FullFieldCleanTM2.machine,FullFieldCleanTM2.finish,EvalDrainTM2.machine]
    have hu' : u.l=none := by rw [←Option.some.inj h];simp [hh,liftStmt,TM2.stepAux]
    exact False.elim (hu hu')
  · simp [machine,he]

private theorem prep_initial (t : Tag) (d : List Unit) (x y : List Bool) (v : FactorDispatchInputsTM2.Register) :
    Related prepLayout Phase.prep (fun _ => .invalid)
      (liftCfg prepReg (FactorDispatchInputsTM2.start t d x y v)) (start t d x y v) := by
  refine ⟨rfl,rfl,?_⟩
  funext k;cases k <;> first | rfl | (change List.map id _=_;rw [List.map_id_fun];rfl)

theorem encoded_fixed {w : ℕ} (t : FixedFactorMachine.Tag) (i j : Fin (size t.factor))
    (hi : i.val<2^w) (hj : j.val<2^w) (d : List Unit) (v : FactorDispatchInputsTM2.Register) :
    ∃ k≤2*w+6, ∃ z s,
      Ticks (TM2.step machine) k (start (.fixed t) d (bits w i.val) (bits w j.val) v)
        ⟨some .done,z,s⟩ ∧ s .out=[factorBit t.factor i j] := by
  obtain ⟨k,hk,z,e⟩ := FactorDispatchInputsTM2.encoded_fixed t i j hi hj d v
  have e' := lift_run prepReg FactorDispatchInputsTM2.machine e
  obtain ⟨⟨p,v',s⟩,f,hp,hf⟩ := relocate_active prepLayout Phase.prep (fun _ => .invalid)
    (liftStmt prepReg ∘ FactorDispatchInputsTM2.machine) machine prep_code e' (by simp [liftCfg])
    (prep_initial (.fixed t) d (bits w i.val) (bits w j.val) v)
  obtain ⟨hp1,hpv,hps⟩ := hp
  change p=some (.prep .fixedDone) at hp1
  subst p
  have ho := congrFun hps FactorDispatchInputsTM2.Bank.fixedOut
  change List.map id (s .out)=[factorBit t.factor i j] at ho
  rw [List.map_id_fun] at ho
  exact ⟨k+1,by omega,v',s,ticks_join f (ticks_one rfl),ho⟩


private theorem field_initial_other (d : List Unit) (x y : Option (List K)) (b : FullFieldTM2.Bank)
    (hd : b≠FullFieldTM2.degreeBank) (hl : b≠FullFieldTM2.leftBank) (hr : b≠FullFieldTM2.rightBank) :
    (FullFieldCleanTM2.input d x y none).stk b=[] := by
  cases b with
  | mdl b => fin_cases b <;> first | exact False.elim (hd rfl) | rfl
  | eq b => fin_cases b <;> rfl
  | dif b => fin_cases b <;> first | exact False.elim (hl rfl) | exact False.elim (hr rfl) | rfl
  | sq b => fin_cases b <;> rfl
  | out => rfl

private theorem field_other_slot (b : FullFieldTM2.Bank)
    (hd : b≠FullFieldTM2.degreeBank) (hl : b≠FullFieldTM2.leftBank) (hr : b≠FullFieldTM2.rightBank) :
    fieldSlot b=.field b := by
  cases b with
  | mdl b => cases b <;> first | rfl | exact False.elim (hd rfl)
  | dif b => cases b <;> first | rfl | exact False.elim (hl rfl) | exact False.elim (hr rfl)
  | _ => rfl

private theorem field_project (s : (k : Bank) → List (Alphabet k)) (d : List Unit) (x y : Option (List K))
    (hd : s (.prep .degree)=d) (hl : s (.prep (.decode (.decoder false .out)))=x.getD [])
    (hr : s (.prep (.decode (.decoder true .out)))=y.getD [])
    (he : ∀ b,s (.field b)=[]) :
    project fieldLayout s=(FullFieldCleanTM2.input d x y none).stk := by
  funext b
  by_cases hD : b=FullFieldTM2.degreeBank
  · subst b
    change List.map id (s (.prep .degree))=d
    rw [List.map_id_fun,hd];rfl
  by_cases hL : b=FullFieldTM2.leftBank
  · subst b
    change List.map id (s (.prep (.decode (.decoder false .out))))=x.getD []
    rw [List.map_id_fun,hl];rfl
  by_cases hR : b=FullFieldTM2.rightBank
  · subst b
    change List.map id (s (.prep (.decode (.decoder true .out))))=y.getD []
    rw [List.map_id_fun,hr];rfl
  rw [field_initial_other d x y b hD hL hR]
  unfold project
  have hf : s (fieldLayout.slot b)=[] := by
    change s (fieldSlot b)=[]
    exact (field_other_slot b hD hL hR).symm ▸ he b
  rw [hf]
  rfl

private theorem entry_eq (d : List Unit) (x y : Option (List K)) :
    (FullFieldCleanTM2.input d x y none).l=some (fieldEntry x.isSome y.isSome) := by
  cases x <;> cases y <;> rfl

noncomputable def paleyPrice (w a : ℕ) : ℕ :=
  6*a+10+2*PaleyAddressDecodeMachine.decodePrice w a+FullFieldCleanTM2.price a

theorem encoded_paley {w : ℕ} (hw : 3<2^w) (j : ℕ) (i k : Fin (3^(2*j+1)+1))
    (hi : i.val<2^w) (hk : k.val<2^w) (v : FactorDispatchInputsTM2.Register) :
    ∃ n≤paleyPrice w (2*j+1), ∃ z s,
      Ticks (TM2.step machine) n
        (start .paley (List.replicate (2*j+1) ()) (bits w i.val) (bits w k.val) v)
        ⟨some .done,z,s⟩ ∧ s .out=[paleyBit j i k] := by
  let a := 2*j+1
  let D := List.replicate a ()
  let I := bits w i.val
  let J := bits w k.val
  let x := decodeWord a i
  let y := decodeWord a k
  let X := x.map TernaryIterator.encode
  let Y := y.map TernaryIterator.encode
  obtain ⟨n,hn,z,t,e,hD,hX,hY,hO⟩ := FactorDispatchInputsTM2.encoded_paleyInputs hw i k hi hk v
  have e' := lift_run prepReg FactorDispatchInputsTM2.machine e
  obtain ⟨⟨p,z',s⟩,f,hp,hf⟩ := relocate_active prepLayout Phase.prep (fun _ => .invalid)
    (liftStmt prepReg ∘ FactorDispatchInputsTM2.machine) machine prep_code e' (by simp [liftCfg]) (prep_initial .paley D I J v)
  obtain ⟨hp1,hpz,hps⟩ := hp
  change p=some (.prep (.decode (.done x.isSome y.isSome))) at hp1
  subst p
  have hdeg := congrFun hps FactorDispatchInputsTM2.Bank.degree
  change List.map id (s (.prep .degree))=t .degree at hdeg
  rw [List.map_id_fun] at hdeg
  have hleft := congrFun hps (FactorDispatchInputsTM2.Bank.decode (.decoder false .out))
  change List.map id (s (.prep (.decode (.decoder false .out))))=t (.decode (.decoder false .out)) at hleft
  rw [List.map_id_fun] at hleft
  have hright := congrFun hps (FactorDispatchInputsTM2.Bank.decode (.decoder true .out))
  change List.map id (s (.prep (.decode (.decoder true .out))))=t (.decode (.decoder true .out)) at hright
  rw [List.map_id_fun] at hright
  have hout := congrFun hps FactorDispatchInputsTM2.Bank.fixedOut
  change List.map id (s .out)=t .fixedOut at hout
  rw [List.map_id_fun,hO] at hout
  have hempty (b : FullFieldTM2.Bank) : s (.field b)=[] := hf _ (by intro k;cases k <;> simp [prepLayout,prepSlot])
  have hstart : (FullFieldCleanTM2.input D X Y none).l=some (fieldEntry x.isSome y.isSome) := by
    simpa only [X,Y,Option.isSome_map] using entry_eq D X Y
  have hseed : TM2.step machine ⟨some (.prep (.decode (.done x.isSome y.isSome))),z',s⟩ =
      some ⟨some (.field (fieldEntry x.isSome y.isSome)),fieldReg.put none,s⟩ := rfl
  obtain ⟨m,hm,z₁,t₁,g,hL,hR,hBit,hClean⟩ := FullFieldCleanTM2.encoded_clean a x y none
  have g' := lift_run fieldReg FullFieldCleanTM2.machine g
  obtain ⟨⟨p,z₂,s₂⟩,f₂,hp₂,hf₂⟩ := relocate_active fieldLayout Phase.field (fun _ => .invalid)
    (liftStmt fieldReg ∘ FullFieldCleanTM2.machine) machine field_code g' (by simp [liftCfg])
    (b := ⟨some (.field (fieldEntry x.isSome y.isSome)),fieldReg.put none,s⟩) (by
      refine ⟨?_,rfl,field_project s D X Y (hdeg.trans hD) (hleft.trans hX) (hright.trans hY) hempty⟩
      simp only [Label,liftCfg]
      rw [show (FullFieldCleanTM2.input (List.replicate a ()) (x.map TernaryIterator.encode) (y.map TernaryIterator.encode) none).l=some (fieldEntry x.isSome y.isSome) from hstart])
  obtain ⟨hp₂a,hpz₂,hps₂⟩ := hp₂
  change p=some (.field FullFieldCleanTM2.finish) at hp₂a
  subst p
  have hBit' := congrFun hps₂ FullFieldTM2.Bank.out
  change List.map id (s₂ (.field .out))=t₁ .out at hBit'
  rw [List.map_id_fun,hBit] at hBit'
  rw [(Gates.fullField_spec a x y).1] at hBit'
  change s₂ (.field .out)=[paleyBit j i k] at hBit'
  have hout' : s₂ .out=[] := (hf₂ .out (by intro b;cases b <;>
    (try cases_type FullFieldTM2.M) <;> (try cases_type FullFieldTM2.D) <;> simp [fieldLayout,fieldSlot])).trans hout
  let b := paleyBit j i k
  have hpeek : TM2.step machine ⟨some (.field FullFieldCleanTM2.finish),z₂,s₂⟩ =
      some ⟨some (.emit b),some (.inr (.inr b)),s₂⟩ := by
    simp [TM2.step,machine,fieldDone,FullFieldCleanTM2.finish,TM2.stepAux,hBit',b];constructor <;> rfl
  have hemit : TM2.step machine ⟨some (.emit b),some (.inr (.inr b)),s₂⟩ =
      some ⟨some .done,some (.inr (.inr b)),Function.update s₂ .out [b]⟩ := by
    simp [TM2.step,machine,TM2.stepAux,hout']
  exact ⟨n+1+m+1+1,by change m≤FullFieldCleanTM2.price (2*j+1) at hm;unfold paleyPrice;omega,_,_,ticks_join (ticks_join (ticks_join (ticks_join f (ticks_one hseed)) f₂) (ticks_one hpeek)) (ticks_one hemit),
    Function.update_self _ _ _⟩

end Patience.Orders.Query.FactorEvalTM2
