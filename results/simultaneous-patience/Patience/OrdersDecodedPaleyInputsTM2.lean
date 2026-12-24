module
public import Patience.OrdersPaleyAddressDecodeTM2
public import Patience.OrdersStackFanoutTM2

/-! # Actual Paley input preparation before the Field machine
Unary degree is physically fanned out into two independent decoder counts,
then both binary decoders run. The original degree and both decoded trit
word owners are presented directly to the field arithmetic. -/
@[expose] public section
namespace Patience.Orders.Query.DecodedPaleyInputsTM2
open Turing Patience.Orders.Binary Patience.Orders.FieldSearch Patience.Orders StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := PaleyAddressDecodeTM2.Register
inductive Bank
  | fan (b : StackFanoutTM2.Bank)
  | decoder (right : Bool) (b : PaleyAddressDecodeTM2.Bank)
deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type
  | .fan _ => Unit | .decoder _ b => PaleyAddressDecodeTM2.Alphabet b
inductive Phase
  | seed
  | fanout (p : StackFanoutTM2.Phase Unit)
  | left (p : PaleyAddressDecodeTM2.Phase)
  | right (left : Bool) (p : PaleyAddressDecodeTM2.Phase)
  | done (left right : Bool) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def fanReg : RegisterView (Option Unit) Register :=
  ⟨fun v => v.1.map (fun _ => ()),fun v => (v.map (fun _ => false),none),by intro v; cases v <;> rfl⟩
def fanLayout : Layout (StackFanoutTM2.Alphabet Unit) Alphabet :=
  ⟨⟨Bank.fan,fun _ _ h => Bank.fan.inj h⟩,fun _ => Equiv.refl Unit⟩
def decoderSlot : Bool → PaleyAddressDecodeTM2.Bank → Bank
  | false,.count => .fan .copyA | true,.count => .fan .copyB
  | b,k => .decoder b k
def decoderLayout (b : Bool) : Layout PaleyAddressDecodeTM2.Alphabet Alphabet :=
  ⟨⟨decoderSlot b,by intro a c h; cases b <;> cases a <;> cases c <;> simp_all [decoderSlot]⟩,
    fun k => by cases b <;> cases k <;> rfl⟩
def leftNext : Register → Phase
  | (some b,_) => .right b (.pred true,.initRead,.done) | _ => .invalid
def rightNext (b : Bool) : Register → Phase
  | (some c,_) => .done b c | _ => .invalid
def machine : Phase → Stmt
  | .seed => .load (fun _ => fanReg.put none) (.goto (fun _ => .fanout (.scan,true)))
  | .fanout p => relocate fanLayout Phase.fanout (fun _ => .left (.pred true,.initRead,.done))
      (liftStmt fanReg (StackFanoutTM2.machine p))
  | .left p => relocate (decoderLayout false) Phase.left leftNext (PaleyAddressDecodeTM2.machine p)
  | .right b p => relocate (decoderLayout true) (Phase.right b) (rightNext b) (PaleyAddressDecodeTM2.machine p)
  | .done .. | .invalid => .halt

def owned (d s a b : List Unit) (x y : PaleyAddressDecodeMachine.Config) : (k : Bank) → List (Alphabet k)
  | .fan .source => d | .fan .scratch => s | .fan .copyA => a | .fan .copyB => b
  | .decoder false k => PaleyAddressDecodeTM2.bank x k
  | .decoder true k => PaleyAddressDecodeTM2.bank y k
def start (d : List Unit) (x y : List Bool) (v : Register) : Cfg :=
  ⟨some .seed,v,owned d [] [] [] (PaleyAddressDecodeMachine.start x []) (PaleyAddressDecodeMachine.start y [])⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | fanout p => rw [machine,relocate_calls,lift_calls]; exact StackFanoutTM2.stack_calls p
  | left p => rw [machine,relocate_calls]; exact PaleyAddressDecodeTM2.stack_calls p
  | right b p => rw [machine,relocate_calls]; exact PaleyAddressDecodeTM2.stack_calls p
  | _ => exact Nat.zero_le _

theorem encoded_inputs {w a : ℕ} (hw : 3<2^w) (i j : Fin (3^a+1)) (hi : i.val<2^w) (hj : j.val<2^w) (v : Register) :
    ∃ k≤6*a+6+2*PaleyAddressDecodeMachine.decodePrice w a, ∃ z banks,
      Ticks (TM2.step machine) k (start (List.replicate a ()) (bits w i.val) (bits w j.val) v)
        ⟨some (.done (decodeWord a i).isSome (decodeWord a j).isSome),z,banks⟩ ∧
      banks (.fan .source)=List.replicate a () ∧
      banks (.decoder false .out)=((decodeWord a i).map TernaryIterator.encode).getD [] ∧
      banks (.decoder true .out)=((decodeWord a j).map TernaryIterator.encode).getD [] := by
  let D := List.replicate a ()
  let I := bits w i.val
  let J := bits w j.val
  let X := PaleyAddressDecodeMachine.start I []
  let Y := PaleyAddressDecodeMachine.start J []
  let s0 := owned D [] [] [] X Y
  let s1 := owned D [] D D X Y
  have seed : TM2.step machine (start D I J v)=some ⟨some (.fanout (.scan,true)),fanReg.put none,s0⟩ := rfl
  obtain ⟨k,hk,z,t⟩ := StackFanoutTM2.encoded_double D none
  have t' := lift_run fanReg StackFanoutTM2.machine t
  obtain ⟨s,e,hp,hf⟩ := halt_to_next fanLayout Phase.fanout (fun _ => .left (.pred true,.initRead,.done))
    (liftStmt fanReg ∘ StackFanoutTM2.machine) machine (fun _ => rfl) t'
    (b := ⟨some (.fanout (.scan,true)),fanReg.put none,s0⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext b
      cases b <;> first | rfl | (change List.map id D=D; rw [List.map_id_fun]; rfl))
  have es : s=s1 := by
    funext b
    cases b with
    | fan b =>
      have h := congrFun hp b
      change List.map id (s (.fan b))=_ at h
      rw [List.map_id_fun] at h
      cases b <;> exact h
    | decoder b c => cases b <;> exact hf (.decoder _ c) (by intro k; exact Bank.noConfusion)
  rw [es] at e
  obtain ⟨l,hl,c,t2,hpc,hcount,hout⟩ := PaleyAddressDecodeTM2.encoded_decode_frame hw i hi (fanReg.put z)
  obtain ⟨s2,e2,hp2,hf2⟩ := halt_to_next (decoderLayout false) Phase.left leftNext
    PaleyAddressDecodeTM2.machine machine (fun _ => rfl) t2
    (b := ⟨some (.left (.pred true,.initRead,.done)),fanReg.put z,s1⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext b
      cases b with
      | input => change List.map id I=I; rw [List.map_id_fun];rfl
      | count => change List.map id D=D; rw [List.map_id_fun];rfl
      | div b => cases b <;> first | rfl | (rename_i k; cases k <;> rfl)
      | _ => rfl)
  have er : PaleyAddressDecodeTM2.result c.phase=(some (decodeWord a i).isSome,none) := by rw [hpc];rfl
  rw [er] at e2
  have hlout : s2 (.decoder false .out)=((decodeWord a i).map TernaryIterator.encode).getD [] := by
    have h := congrFun hp2 .out
    change List.map id (s2 (.decoder false .out))=c.out at h
    rw [List.map_id_fun] at h
    exact h.trans hout
  have hfan (b : StackFanoutTM2.Bank) (hb : b≠.copyA) : s2 (.fan b)=s1 (.fan b) :=
    hf2 _ (by intro k;cases k <;> first | exact Bank.noConfusion | (intro e; exact hb (Bank.fan.inj e)))
  have hright (b : PaleyAddressDecodeTM2.Bank) : s2 (.decoder true b)=s1 (.decoder true b) :=
    hf2 _ (by intro k; cases k <;> first | exact Bank.noConfusion | (intro e; cases e))
  obtain ⟨r,hr,c',t3,hpc',hcount',hout'⟩ := PaleyAddressDecodeTM2.encoded_decode_frame hw j hj (some (decodeWord a i).isSome,none)
  obtain ⟨s3,e3,hp3,hf3⟩ := halt_to_next (decoderLayout true) (Phase.right (decodeWord a i).isSome) (rightNext (decodeWord a i).isSome)
    PaleyAddressDecodeTM2.machine machine (fun _ => rfl) t3
    (b := ⟨some (leftNext (some (decodeWord a i).isSome,none)),(some (decodeWord a i).isSome,none),s2⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext b
      cases b with
      | count =>
        change List.map id (s2 (.fan .copyB))=D
        rw [List.map_id_fun,hfan .copyB (by decide)];rfl
      | input =>
        change List.map id (s2 (.decoder true .input))=J
        rw [List.map_id_fun,hright];rfl
      | div b =>
        change List.map id (s2 (.decoder true (.div b)))=_
        rw [List.map_id_fun,hright];rfl
      | work =>
        change List.map id (s2 (.decoder true .work))=[]
        rw [List.map_id_fun,hright];rfl
      | out =>
        change List.map id (s2 (.decoder true .out))=[]
        rw [List.map_id_fun,hright];rfl)
  have er' : PaleyAddressDecodeTM2.result c'.phase=(some (decodeWord a j).isSome,none) := by rw [hpc'];rfl
  rw [er'] at e3
  have hsD : s3 (.fan .source)=D :=
    (hf3 _ (by intro k;cases k <;> first | exact Bank.noConfusion | decide)).trans
      ((hfan .source (by decide)).trans rfl)
  have hleft : s3 (.decoder false .out)=((decodeWord a i).map TernaryIterator.encode).getD [] :=
    (hf3 _ (by intro k;cases k <;> first | exact Bank.noConfusion | (intro e;cases e))).trans hlout
  have hright' : s3 (.decoder true .out)=((decodeWord a j).map TernaryIterator.encode).getD [] := by
    have h := congrFun hp3 .out
    change List.map id (s3 (.decoder true .out))=c'.out at h
    rw [List.map_id_fun] at h
    exact h.trans hout'
  simp [D,List.length_replicate] at hk
  refine ⟨1+k+l+r,by omega,_,s3,ticks_join (ticks_join (ticks_join (ticks_one seed) e) e2) e3,hsD,hleft,hright'⟩

noncomputable section
deriving instance Fintype for Phase
end

end Patience.Orders.Query.DecodedPaleyInputsTM2
