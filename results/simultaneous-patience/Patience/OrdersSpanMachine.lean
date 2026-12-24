module
public import Patience.OrdersSpanPacketMachine
public import Patience.OrdersSpanWordTransformMachine
public import Patience.OrdersAdditionMachine

/-! # Actual source span: saturating subtraction, increment, and cutoff
Finite control selects the verified projected data path. A handoff
takes only the previous stage's physical output banks. Empty scratch
is checked in each terminal pattern; residual nonempty words are kept.
-/
@[expose] public section
namespace Patience.Orders.Query.SpanMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Packet := SpanPacketMachine.Config
abbrev Transform := SpanWordTransformMachine.Config
abbrev Sub := ConditionalMachine.Config
abbrev Add := AdditionMachine.Config
abbrev Compare := PreservedCompareMachine.Config

structure Operands where
  size : Word
  rank : Word
deriving DecidableEq, Repr

structure Residual where
  trial : Word
  difference : Word
  one : Word
deriving DecidableEq, Repr

inductive Config
  | packet0 (c : Packet)
  | subtract (owner : Operands) (c : Sub)
  | mask (owner : Operands) (c : Transform)
  | constant1 (owner : Operands) (trial : Word) (c : Transform)
  | packet1 (owner : Operands) (trial : Word) (c : Packet)
  | add (owner : Operands) (past : Residual) (c : Add)
  | constant23 (owner : Operands) (past : Residual) (c : Transform)
  | compare (owner : Operands) (past : Residual) (c : Compare)
  | done (owner : Operands) (past : Residual) (span literal : Word) (large : Bool)
deriving DecidableEq, Repr

abbrev Control := SpanPacketMachine.Control ⊕ (ConditionalMachine.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ (SpanWordTransformMachine.Phase ⊕
  (SpanPacketMachine.Control ⊕ (AdditionMachine.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ (PreservedCompareMachine.Phase ⊕ Bool)))))))

def control : Config → Control
  | .packet0 c => .inl (SpanPacketMachine.control c)
  | .subtract _ c => .inr (.inl c.pc)
  | .mask _ c => .inr (.inr (.inl c.pc))
  | .constant1 _ _ c => .inr (.inr (.inr (.inl c.pc)))
  | .packet1 _ _ c => .inr (.inr (.inr (.inr (.inl (SpanPacketMachine.control c)))))
  | .add _ _ c => .inr (.inr (.inr (.inr (.inr (.inl c.pc)))))
  | .constant23 _ _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inl c.pc))))))
  | .compare _ _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c.pc)))))))
  | .done _ _ _ _ b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))))

def step : Config → Config
  | .packet0 c =>
    match c with
    | ⟨.done,_,xs,ys,[],[],[],packet⟩ => .subtract ⟨xs,ys⟩ (ConditionalMachine.start packet)
    | _ => .packet0 (SpanPacketMachine.step c)
  | .subtract own c =>
    match c with
    | ⟨.done,[],[],[],b::xs⟩ => .mask own (SpanWordTransformMachine.start (.mask b) xs)
    | _ => .subtract own (ConditionalMachine.step c)
  | .mask own c =>
    match c with
    | ⟨.done,xs,[],[],out⟩ => .constant1 own xs (SpanWordTransformMachine.start (.literal 1) out)
    | _ => .mask own (SpanWordTransformMachine.step c)
  | .constant1 own trial c =>
    match c with
    | ⟨.done,xs,[],[],out⟩ => .packet1 own trial (SpanPacketMachine.start false xs out)
    | _ => .constant1 own trial (SpanWordTransformMachine.step c)
  | .packet1 own trial c =>
    match c with
    | ⟨.done,_,xs,ys,[],[],[],packet⟩ => .add own ⟨trial,xs,ys⟩ (AdditionMachine.start packet)
    | _ => .packet1 own trial (SpanPacketMachine.step c)
  | .add own past c =>
    match c with
    | ⟨.done,[],[],out⟩ => .constant23 own past (SpanWordTransformMachine.start (.literal 23) out)
    | _ => .add own past (AdditionMachine.step c)
  | .constant23 own past c =>
    match c with
    | ⟨.done,xs,[],[],out⟩ => .compare own past (PreservedCompareMachine.start xs out)
    | _ => .constant23 own past (SpanWordTransformMachine.step c)
  | .compare own past c =>
    match c with
    | ⟨.done b,xs,ys,[],[]⟩ => .done own past xs ys b
    | _ => .compare own past (PreservedCompareMachine.step c)
  | .done a r xs ys b => .done a r xs ys b

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (xs ys : Word) : Config := .packet0 (SpanPacketMachine.start true xs ys)

def Within (n : ℕ) (c d : Config) : Prop := ∃ k≤n, run k c=d

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one (c : Config) : Within 1 c (step c) := ⟨1,le_rfl,rfl⟩

/-- Lift an actual sub-run until its terminal control, without executing
a full-bank reset or assuming the sub-run's bound is its exact halt time. -/
theorem lift {C : Type} (f : C → Config) (r : ℕ → C → C) (s : C → C) (stop : C → Prop)
    (zero : ∀ x, r 0 x=x) (succ : ∀ n x, r (n+1) x=r n (s x))
    (stable : ∀ x, stop x → s x=x)
    (drive : ∀ x, ¬stop x → step (f x)=f (s x))
    (n : ℕ) (a z : C) (e : r n a=z) : Within n (f a) (f z) := by
  have still (x : C) (h : stop x) : ∀ i, r i x=x := by
    intro i
    induction i with
    | zero => exact zero _
    | succ i ih => rwa [succ,stable _ h]
  induction n generalizing a with
  | zero =>
    rw [zero] at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : stop a
    · rw [still _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · rw [succ] at e
      obtain ⟨k,hk,he⟩ := ih (s a) e
      exact ⟨k+1,by omega,by simpa only [run,drive _ h] using he⟩

def packPhase (a : Option (Operands × Word)) (p : Packet) : Config :=
  match a with
  | none => .packet0 p
  | some (owner,trial) => .packet1 owner trial p

theorem pack_lift (a : Option (Operands × Word)) (n : ℕ) (q z : Packet)
    (h : SpanPacketMachine.run n q=z) : Within n (packPhase a q) (packPhase a z) := by
  refine lift (packPhase a) SpanPacketMachine.run SpanPacketMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanPacketMachine.step,h]
  · intro c hc
    rcases c with ⟨p,b,l,r,sl,sr,rev,out⟩
    cases a <;> cases p <;> first | rfl | exact False.elim (hc rfl)

theorem subtract_lift (a : Operands) (n : ℕ) (q z : Sub)
    (h : ConditionalMachine.run n q=z) : Within n (.subtract a q) (.subtract a z) := by
  refine lift (.subtract a) ConditionalMachine.run ConditionalMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [ConditionalMachine.step,h]
  · intro c hc
    rcases c with ⟨p,i,o,d,u⟩
    cases p <;> first | rfl | exact False.elim (hc rfl)

inductive Purpose
  | mask (owner : Operands)
  | one (owner : Operands) (trial : Word)
  | cutoff (owner : Operands) (past : Residual)

def transformPhase (p : Purpose) (c : Transform) : Config :=
  match p with
  | .mask a => .mask a c
  | .one a t => .constant1 a t c
  | .cutoff a r => .constant23 a r c

theorem transform_lift (p : Purpose) (n : ℕ) (q z : Transform)
    (h : SpanWordTransformMachine.run n q=z) :
    Within n (transformPhase p q) (transformPhase p z) := by
  refine lift (transformPhase p) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => c.pc=.done) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨r,src,s,rev,out⟩
    cases p <;> cases r <;> first | rfl | exact False.elim (hc rfl)

theorem add_lift (a : Operands) (p : Residual) (n : ℕ) (q z : Add)
    (h : AdditionMachine.run n q=z) : Within n (.add a p q) (.add a p z) := by
  refine lift (.add a p) AdditionMachine.run AdditionMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [AdditionMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,s,out⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

def compared (c : Compare) : Prop := ∃ b, c.pc=.done b

theorem compare_lift (a : Operands) (p : Residual) (n : ℕ) (q z : Compare)
    (h : PreservedCompareMachine.run n q=z) : Within n (.compare a p q) (.compare a p z) := by
  refine lift (.compare a p) PreservedCompareMachine.run PreservedCompareMachine.step
    compared (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    obtain ⟨b,hb⟩ := h
    simp only [PreservedCompareMachine.step,hb]
  · intro c hc
    rcases c with ⟨pc,l,r,s,t⟩
    cases pc <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)


theorem one_of_eq {c d : Config} (h : step c=d) : Within 1 c d := by
  rw [←h]
  exact one c

private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

def price (w : ℕ) :=
  SpanPacketMachine.price true w+1+(7*(w+5)+3)+1+
    SpanWordTransformMachine.price (w+5)+1+SpanWordTransformMachine.price (w+5)+1+
    SpanPacketMachine.price false (w+5)+1+(5*(w+5)+2)+1+
    SpanWordTransformMachine.price (w+5)+1+PreservedCompareMachine.price (w+5)+1

theorem price_eq (w : ℕ) : price w=69*w+340 := by
  simp only [price,SpanPacketMachine.price,SpanWordTransformMachine.price,
    PreservedCompareMachine.price,ite_true,ite_false,Bool.false_eq_true]
  omega

set_option maxHeartbeats 800000 in
theorem physical_span {w N rank : ℕ} (hN : N<2^w) (hk : rank<2^w) :
    let L := w+5
    let d := N-rank
    let T := d+1
    let trial := if N<rank then N else d
    Within (69*w+340) (start (bits w N) (bits w rank))
      (.done ⟨bits w N,bits w rank⟩ ⟨bits L trial,bits L d,bits L 1⟩
        (bits L T) (bits L 23) (decide (23≤T))) := by
  let L := w+5
  let d := N-rank
  let T := d+1
  let trial := if N<rank then N else d
  let b := decide (rank≤N)
  let own : Operands := ⟨bits w N,bits w rank⟩
  let past : Residual := ⟨bits L trial,bits L d,bits L 1⟩
  let ge := decide (23≤T)
  have hp : 2^L=32*2^w := by rw [show L=w+5 from rfl,pow_add]; omega
  have hpos : 0<2^w := by positivity
  have hN' : N<2^L := by omega
  have hk' : rank<2^L := by omega
  have hT : T<2^L := by change N-rank+1<2^L; omega
  have h23 : 23<2^L := by omega
  have p0 := pack_lift none _ _ _ (SpanPacketMachine.widened_operand_input hN hk)
  let subStart := ConditionalMachine.start (ConditionalMachine.interleave (bits L N) (bits L rank))
  have e0 : step (.packet0 ⟨.done,true,bits w N,bits w rank,[],[],[],
      ConditionalMachine.interleave (bits L N) (bits L rank)⟩)=.subtract own subStart := rfl
  have s1 := (ConditionalMachine.io_correct L N rank hN' hk').2
  have p1 := subtract_lift own _ _ _ s1
  let maskStart := SpanWordTransformMachine.start (.mask b) (bits L trial)
  have e1 : step (.subtract own ⟨.done,[],[],[],b::bits L trial⟩)=.mask own maskStart := rfl
  have s2 := SpanWordTransformMachine.mask_input b (bits L trial)
  have e2b : (if b then bits L trial else List.replicate (bits L trial).length false)=bits L d := by
    by_cases h : rank≤N
    · simp [b,trial,h,show ¬N<rank by omega]
    · simp [b,h,bits_length,←bits_zero,d,Nat.sub_eq_zero_of_le (by omega : N≤rank)]
  rw [e2b,bits_length] at s2
  have p2 := transform_lift (.mask own) _ _ _ s2
  let oneStart := SpanWordTransformMachine.start (.literal 1) (bits L d)
  have e2 : step (.mask own ⟨.done,bits L trial,[],[],bits L d⟩)=.constant1 own (bits L trial) oneStart := rfl
  have s3 := SpanWordTransformMachine.literal_input 1 (bits L d)
  simp only [bits_length] at s3
  have p3 := transform_lift (.one own (bits L trial)) _ _ _ s3
  let pack1Start := SpanPacketMachine.start false (bits L d) (bits L 1)
  have e3 : step (.constant1 own (bits L trial) ⟨.done,bits L d,[],[],bits L 1⟩)=
    .packet1 own (bits L trial) pack1Start := rfl
  have s4 := SpanPacketMachine.packet_input false (bits L d) (bits L 1) (by simp [bits_length])
  simp only [bits_length,Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at s4
  have p4 := pack_lift (some (own,bits L trial)) _ _ _ s4
  let addStart := AdditionMachine.start (ConditionalMachine.interleave (bits L d) (bits L 1))
  have e4 : step (.packet1 own (bits L trial) ⟨.done,false,bits L d,bits L 1,[],[],[],
    ConditionalMachine.interleave (bits L d) (bits L 1)⟩)=.add own past addStart := rfl
  have s5 := (AdditionMachine.io_correct L d 1 hT).2
  have p5 := add_lift own past _ _ _ s5
  let cutoffStart := SpanWordTransformMachine.start (.literal 23) (bits L T)
  have e5 : step (.add own past ⟨.done,[],[],bits L T⟩)=.constant23 own past cutoffStart := rfl
  have s6 := SpanWordTransformMachine.literal_input 23 (bits L T)
  simp only [bits_length] at s6
  have p6 := transform_lift (.cutoff own past) _ _ _ s6
  let cmpStart := PreservedCompareMachine.start (bits L T) (bits L 23)
  have e6 : step (.constant23 own past ⟨.done,bits L T,[],[],bits L 23⟩)=
      .compare own past cmpStart := rfl
  have s7 := PreservedCompareMachine.physical_conditional L T 23
  simp only [conditional_spec hT h23] at s7
  have p7 := compare_lift own past _ _ _ s7
  have e7 : step (.compare own past ⟨.done ge,bits L T,bits L 23,[],[]⟩)=
    .done own past (bits L T) (bits L 23) ge := rfl
  have h01 := join (join p0 (one_of_eq e0)) p1
  have h23' := join (join (join h01 (one_of_eq e1)) p2) (one_of_eq e2)
  have h45 := join (join (join (join h23' p3) (one_of_eq e3)) p4) (one_of_eq e4)
  have h67 := join (join (join (join h45 p5) (one_of_eq e5)) p6) (one_of_eq e6)
  have h := join (join h67 p7) (one_of_eq e7)
  rw [←price_eq]
  exact h

def result : Config → Option (Word × Bool)
  | .done _ _ xs _ b => some (xs,b)
  | _ => none

theorem physical_spanRun {w N rank : ℕ} (hN : N<2^w) (hk : rank<2^w) :
    ∃ n≤69*w+340,
      result (run n (start (bits w N) (bits w rank)))=
        some (bits (w+5) (spanRun w N rank).1.1,(spanRun w N rank).1.2) := by
  obtain ⟨n,hn,h⟩ := physical_span hN hk
  rw [spanRun_spec hN hk]
  exact ⟨n,hn,by rw [h]; rfl⟩

end Patience.Orders.Query.SpanMachine
