module
public import Patience.OrdersFixedFactorTM2
public import Patience.OrdersFactorDispatchMachine
public import Patience.OrdersDecodedPaleyInputsTM2
public import Patience.OrdersStackRegisterLinker
public import Patience.OrdersStackActiveLinker

/-! # Actual tagged factor dispatch through the fixed ROM or both Paley decoders.
The Paley branch stops before the field evaluator, with actual decoded physical
trit owners and the original degree. The fixed branch returns its genuine bit. -/
@[expose] public section
namespace Patience.Orders.Query.FactorDispatchInputsTM2
open Turing Patience.Orders.Binary Patience.Orders.FieldSearch Patience.Orders StackLinker StackRegisterLinker StackActiveLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Tag := FactorDispatchMachine.Tag
abbrev Register := Option (FixedFactorTM2.Register ⊕ DecodedPaleyInputsTM2.Register)
inductive Bank | degree | left | right | fixedOut | decode (b : DecodedPaleyInputsTM2.Bank)
deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type
  | .degree => Unit | .decode b => DecodedPaleyInputsTM2.Alphabet b | _ => Bool
inductive Phase | route (tag : Tag) | fixed (p : FixedFactorTM2.Phase)
  | decode (p : DecodedPaleyInputsTM2.Phase) | fixedDone | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def fixedReg : RegisterView FixedFactorTM2.Register Register :=
  ⟨fun | some (.inl v) => v | _ => none,fun v => some (.inl v),fun _ => rfl⟩
def decodeReg : RegisterView DecodedPaleyInputsTM2.Register Register :=
  ⟨fun | some (.inr v) => v | _ => (none,none),fun v => some (.inr v),fun _ => rfl⟩
def fixedSlot : FixedFactorTM2.Bank → Bank
  | .left => .left | .right => .right | .out => .fixedOut
def decodeSlot : DecodedPaleyInputsTM2.Bank → Bank
  | .fan .source => .degree
  | .decoder false .input => .left
  | .decoder true .input => .right
  | b => .decode b
def fixedLayout : Layout FixedFactorTM2.Alphabet Alphabet :=
  ⟨⟨fixedSlot,by intro a b h;cases a <;> cases b <;> simp_all [fixedSlot]⟩,fun k => by cases k <;> rfl⟩
def decodeLayout : Layout DecodedPaleyInputsTM2.Alphabet Alphabet :=
  ⟨⟨decodeSlot,by intro a b h;cases a <;> cases b <;> (try cases_type Bool) <;> (try cases_type Bool) <;> (try cases_type StackFanoutTM2.Bank) <;> (try cases_type StackFanoutTM2.Bank) <;> (try cases_type PaleyAddressDecodeTM2.Bank) <;> (try cases_type PaleyAddressDecodeTM2.Bank) <;> simp_all [decodeSlot]⟩,
    fun k => by cases k with | fan b => cases b <;> rfl | decoder b k => cases b <;> cases k <;> rfl⟩
def machine : Phase → Stmt
  | .route (.fixed t) => .load (fun _ => fixedReg.put none) (.goto (fun _ => .fixed (t,.left 0 1)))
  | .route .paley => .load (fun _ => decodeReg.put (none,none)) (.goto (fun _ => .decode .seed))
  | .fixed p => relocate fixedLayout Phase.fixed (fun _ => .fixedDone) (liftStmt fixedReg (FixedFactorTM2.machine p))
  | .decode (.done _ _) => .halt
  | .decode p => relocate decodeLayout Phase.decode (fun _ => .invalid) (liftStmt decodeReg (DecodedPaleyInputsTM2.machine p))
  | .fixedDone | .invalid => .halt

def owned (d : List Unit) (x y o : List Bool) : (k : Bank) → List (Alphabet k)
  | .degree => d | .left => x | .right => y | .fixedOut => o | .decode _ => []
def start (t : Tag) (d : List Unit) (x y : List Bool) (v : Register) : Cfg :=
  ⟨some (.route t),v,owned d x y []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | fixed p => rw [machine,relocate_calls,lift_calls]; exact FixedFactorTM2.stack_calls p
  | decode p => cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate decodeLayout Phase.decode (fun _ => .invalid) (liftStmt decodeReg (DecodedPaleyInputsTM2.machine _)))≤1;rw [relocate_calls,lift_calls];exact DecodedPaleyInputsTM2.stack_calls _)
  | route t => cases t <;> exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem encoded_fixed {w : ℕ} (t : FixedFactorMachine.Tag) (i j : Fin (size t.factor))
    (hi : i.val<2^w) (hj : j.val<2^w) (d : List Unit) (v : Register) :
    ∃ k≤2*w+5, ∃ z,
      Ticks (TM2.step machine) k (start (.fixed t) d (bits w i.val) (bits w j.val) v)
        ⟨some .fixedDone,z,owned d [] [] [factorBit t.factor i j]⟩ := by
  let I := bits w i.val
  let J := bits w j.val
  have hseed : TM2.step machine (start (.fixed t) d I J v)=
      some ⟨some (.fixed (t,.left 0 1)),fixedReg.put none,owned d I J []⟩ := rfl
  obtain ⟨k,hk,z,e⟩ := FixedFactorTM2.encoded_fixed t w i j hi hj none
  have e' := lift_run fixedReg FixedFactorTM2.machine e
  obtain ⟨s,f,hp,hf⟩ := halt_to_next fixedLayout Phase.fixed (fun _ => .fixedDone)
    (liftStmt fixedReg ∘ FixedFactorTM2.machine) machine (fun _ => rfl) e'
    (b := ⟨some (.fixed (t,.left 0 1)),fixedReg.put none,owned d I J []⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> first | rfl | (change List.map id _=_;rw [List.map_id_fun];rfl))
  have es : s=owned d [] [] [factorBit t.factor i j] := by
    funext k
    cases k with
    | degree => exact hf .degree (by intro k;cases k <;> decide)
    | decode b => exact hf (.decode b) (by intro k;cases k <;> simp [fixedLayout,fixedSlot])
    | left =>
      have h := congrFun hp FixedFactorTM2.Bank.left
      change List.map id (s .left)=[] at h
      rwa [List.map_id_fun] at h
    | right =>
      have h := congrFun hp FixedFactorTM2.Bank.right
      change List.map id (s .right)=[] at h
      rwa [List.map_id_fun] at h
    | fixedOut =>
      have h := congrFun hp FixedFactorTM2.Bank.out
      change List.map id (s .fixedOut)=[factorBit t.factor i j] at h
      rwa [List.map_id_fun] at h
  rw [es] at f
  exact ⟨1+k,by omega,fixedReg.put z,ticks_join (ticks_one hseed) f⟩

theorem encoded_paleyInputs {w a : ℕ} (hw : 3<2^w) (i j : Fin (3^a+1))
    (hi : i.val<2^w) (hj : j.val<2^w) (v : Register) :
    ∃ k≤6*a+7+2*PaleyAddressDecodeMachine.decodePrice w a, ∃ z s,
      Ticks (TM2.step machine) k (start .paley (List.replicate a ()) (bits w i.val) (bits w j.val) v)
        ⟨some (.decode (.done (decodeWord a i).isSome (decodeWord a j).isSome)),z,s⟩ ∧
      s .degree=List.replicate a () ∧
      s (.decode (.decoder false .out))=((decodeWord a i).map TernaryIterator.encode).getD [] ∧
      s (.decode (.decoder true .out))=((decodeWord a j).map TernaryIterator.encode).getD [] ∧ s .fixedOut=[] := by
  let D := List.replicate a ()
  let I := bits w i.val
  let J := bits w j.val
  have hseed : TM2.step machine (start .paley D I J v)=
      some ⟨some (.decode .seed),decodeReg.put (none,none),owned D I J []⟩ := rfl
  obtain ⟨k,hk,z,t,e,hD,hL,hR⟩ := DecodedPaleyInputsTM2.encoded_inputs hw i j hi hj (none,none)
  have e' := lift_run decodeReg DecodedPaleyInputsTM2.machine e
  obtain ⟨⟨p,z',s⟩,f,hp,hf⟩ := relocate_active decodeLayout Phase.decode (fun _ => .invalid)
    (liftStmt decodeReg ∘ DecodedPaleyInputsTM2.machine) machine
    (by
      intro q v s u h hu
      cases q with
      | done a b =>
        have he : u.l=none := by rw [←Option.some.inj h];rfl
        exact False.elim (hu he)
      | _ => rfl)
    e' (by simp [liftCfg])
    (b := ⟨some (.decode .seed),decodeReg.put (none,none),owned D I J []⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext k
      cases k with
      | fan b => cases b <;> first | rfl | (change List.map id _=_;rw [List.map_id_fun];rfl)
      | decoder b k => cases b <;> cases k <;> first | rfl | (rename_i j;cases j <;> first | rfl | (rename_i k;cases k <;> rfl)) | (change List.map id _=_;rw [List.map_id_fun];rfl))
  obtain ⟨hp1,hz,hps⟩ := hp
  change p=some (.decode (.done (decodeWord a i).isSome (decodeWord a j).isSome)) at hp1
  subst p
  have hdeg := congrFun hps (DecodedPaleyInputsTM2.Bank.fan .source)
  change List.map id (s .degree)=_ at hdeg
  rw [List.map_id_fun] at hdeg
  have hleft := congrFun hps (DecodedPaleyInputsTM2.Bank.decoder false .out)
  change List.map id (s (.decode (.decoder false .out)))=_ at hleft
  rw [List.map_id_fun] at hleft
  have hright := congrFun hps (DecodedPaleyInputsTM2.Bank.decoder true .out)
  change List.map id (s (.decode (.decoder true .out)))=_ at hright
  rw [List.map_id_fun] at hright
  exact ⟨1+k,by omega,z',s,ticks_join (ticks_one hseed) f,hdeg.trans hD,hleft.trans hL,hright.trans hR,
    hf .fixedOut (by intro k;cases k <;> (try cases_type Bool) <;> (try cases_type StackFanoutTM2.Bank) <;> (try cases_type PaleyAddressDecodeTM2.Bank) <;> simp [decodeLayout,decodeSlot])⟩

noncomputable section
local instance : Fintype Tag := Fintype.ofFinite _
local instance : Fintype FixedFactorTM2.Phase := Fintype.ofFinite _
local instance : Fintype DecodedPaleyInputsTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end
end Patience.Orders.Query.FactorDispatchInputsTM2
