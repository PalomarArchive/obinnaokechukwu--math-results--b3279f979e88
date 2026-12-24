module
public import Patience.OrdersSqrtSquareWireMachine

/-! # Literal onehot trial of the existing binary sqrtScan
From three physical words (radicand, current root, and supplied
onehot), add the onehot, wire the two genuine square operands,
execute schoolbook multiplication, then compare its square with
the original radicand. The accept flag names the selected root
bank without a free copy. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtTrialMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Packet := SpanPacketMachine.Config
abbrev Add := AdditionMachine.Config
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config
abbrev Compare := PreservedCompareMachine.Config

structure Frame where
  radicand : Word
  oldRoot : Word
  onehot : Word
deriving DecidableEq, Repr

inductive Config
  | packet (a : Word) (c : Packet)
  | add (f : Frame) (c : Add)
  | wire (f : Frame) (c : Wire)
  | multiply (f : Frame) (c : Mul)
  | compare (root onehot candidate : Word) (c : Compare)
  | done (f : Frame) (candidate square : Word) (accept : Bool)
deriving DecidableEq, Repr

abbrev Control := SpanPacketMachine.Control ⊕ (AdditionMachine.Control ⊕
  (SqrtSquareWireMachine.Phase ⊕ ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕
  (PreservedCompareMachine.Phase ⊕ Bool))))

def control : Config → Control
  | .packet _ c => .inl (SpanPacketMachine.control c)
  | .add _ c => .inr (.inl c.pc)
  | .wire _ c => .inr (.inr (.inl c.pc))
  | .multiply _ c => .inr (.inr (.inr (.inl (c.pc,c.sub.pc))))
  | .compare _ _ _ c => .inr (.inr (.inr (.inr (.inl c.pc))))
  | .done _ _ _ b => .inr (.inr (.inr (.inr (.inr b))))

def step : Config → Config
  | .packet a c =>
    match c with
    | ⟨.done,_,r,h,[],[],[],packet⟩ => .add ⟨a,r,h⟩ (AdditionMachine.start packet)
    | _ => .packet a (SpanPacketMachine.step c)
  | .add f c =>
    match c with
    | ⟨.done,[],[],out⟩ => .wire f (SqrtSquareWireMachine.start out)
    | _ => .add f (AdditionMachine.step c)
  | .wire f c =>
    match c with
    | ⟨.done,b,[],rev⟩ => .multiply f (MultiplicationMachine.start rev b)
    | _ => .wire f (SqrtSquareWireMachine.step c)
  | .multiply f c =>
    match c with
    | ⟨.done,[],b,s,[],[],⟨.done,[],[],[]⟩⟩ =>
      .compare f.oldRoot f.onehot b (PreservedCompareMachine.start f.radicand s)
    | _ => .multiply f (MultiplicationMachine.step c)
  | .compare r h b c =>
    match c with
    | ⟨.done ok,a,s,[],[]⟩ => .done ⟨a,r,h⟩ b s ok
    | _ => .compare r h b (PreservedCompareMachine.step c)
  | .done f b s ok => .done f b s ok

def result : Config → Option Word
  | .done f b _ ok => some (if ok then b else f.oldRoot)
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (a r h : Word) : Config := .packet a (SpanPacketMachine.start false r h)

def Within (n : ℕ) (c d : Config) : Prop := ∃ k≤n, run k c=d

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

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

theorem packet_lift (a : Word) (n : ℕ) (q z : Packet)
    (h : SpanPacketMachine.run n q=z) : Within n (.packet a q) (.packet a z) := by
  refine lift (.packet a) SpanPacketMachine.run SpanPacketMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanPacketMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,b,x,y,l,r,rev,out⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem add_lift (a : Frame) (n : ℕ) (q z : Add)
    (h : AdditionMachine.run n q=z) : Within n (.add a q) (.add a z) := by
  refine lift (.add a) AdditionMachine.run AdditionMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [AdditionMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,acc,out⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem wire_lift (a : Frame) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.wire a q) (.wire a z) := by
  refine lift (.wire a) SqrtSquareWireMachine.run SqrtSquareWireMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SqrtSquareWireMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,src,saved,rev⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem multiply_lift (a : Frame) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.multiply a q) (.multiply a z) := by
  refine lift (.multiply a) MultiplicationMachine.run MultiplicationMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [MultiplicationMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,mul,fac,acc,sav,p,sub⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem compare_lift (r w b : Word) (n : ℕ) (q z : Compare)
    (h : PreservedCompareMachine.run n q=z) :
    Within n (.compare r w b q) (.compare r w b z) := by
  refine lift (.compare r w b) PreservedCompareMachine.run PreservedCompareMachine.step
    (fun c => ∃ ok, c.pc=.done ok) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    obtain ⟨ok,he⟩ := h
    simp only [PreservedCompareMachine.step,he]
  · intro c hc
    rcases c with ⟨pc,l,r0,s,t⟩
    cases pc <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

def price (w : ℕ) := SpanPacketMachine.price false w+1+(5*w+2)+1+
  SqrtSquareWireMachine.price w+1+MultiplicationMachine.productPrice w w+1+
  PreservedCompareMachine.price w+1

theorem price_eq (w : ℕ) : price w=20*w^2+49*w+20 := by
  simp only [price,SpanPacketMachine.price,SqrtSquareWireMachine.price,
    PreservedCompareMachine.price,MultiplicationMachine.sameWidth_price,ite_false,Bool.false_eq_true]
  omega

set_option maxHeartbeats 650000 in
theorem physical_trial {w a r n : ℕ} (hb : r+2^n<2^w)
    (hs : (r+2^n)*(r+2^n)<2^w) :
    let b := r+2^n
    Within (20*w^2+49*w+20) (start (bits w a) (bits w r) (bits w (2^n)))
      (.done ⟨bits w a,bits w r,bits w (2^n)⟩ (bits w b) (bits w (b*b)) (conditional w a (b*b)).1.2) := by
  let b := r+2^n
  let f : Frame := ⟨bits w a,bits w r,bits w (2^n)⟩
  let inp := ConditionalMachine.interleave (bits w r) (bits w (2^n))
  have s0 := SpanPacketMachine.packet_input false (bits w r) (bits w (2^n)) (by simp [bits_length])
  simp only [bits_length,Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at s0
  have p0 := packet_lift (bits w a) _ _ _ s0
  have e0 : step (.packet (bits w a) ⟨.done,false,bits w r,bits w (2^n),[],[],[],inp⟩)=
    .add f (AdditionMachine.start inp) := rfl
  have p1 := add_lift f _ _ _ (AdditionMachine.io_correct w r (2^n) hb).2
  have e1 : step (.add f ⟨.done,[],[],bits w b⟩)=.wire f (SqrtSquareWireMachine.start (bits w b)) := rfl
  have s2 := SqrtSquareWireMachine.physical_square_wires (bits w b)
  simp only [bits_length] at s2
  have p2 := wire_lift f _ _ _ s2
  let sq := bits w (b*b)
  have e2 : step (.wire f ⟨.done,bits w b,[],(bits w b).reverse⟩)=
    .multiply f (MultiplicationMachine.start (bits w b).reverse (bits w b)) := rfl
  have p3 := multiply_lift f _ _ _ (MultiplicationMachine.mulW_input_value w b b hb hb hs)
  have e3 : step (.multiply f ⟨.done,[],bits w b,sq,[],[],MultiplicationMachine.cleanInner⟩)=
    .compare (bits w r) (bits w (2^n)) (bits w b) (PreservedCompareMachine.start (bits w a) sq) := rfl
  have p4 := compare_lift (bits w r) (bits w (2^n)) (bits w b) _ _ _
    (PreservedCompareMachine.physical_conditional w a (b*b))
  let ok := (conditional w a (b*b)).1.2
  have e4 : step (.compare (bits w r) (bits w (2^n)) (bits w b) ⟨.done ok,bits w a,sq,[],[]⟩)=
    .done f (bits w b) sq ok := rfl
  rw [←price_eq]
  exact join (join (join (join (join (join (join (join (join p0 (one e0)) p1) (one e1))
    p2) (one e2)) p3) (one e3)) p4) (one e4)

def nextRoot (w a r n : ℕ) : ℕ :=
  let b := (plus w r (2^n)).1
  let s := (mulW w b b).1
  if (conditional w a s).1.2 then b else r

theorem source_sqrt_trial {w a r n : ℕ} (hb : r+2^n<2^w)
    (hs : (r+2^n)*(r+2^n)<2^w) :
    ∃ ticks≤20*w^2+49*w+20,
      result (run ticks (start (bits w a) (bits w r) (bits w (2^n))))=
        some (bits w (nextRoot w a r n)) := by
  obtain ⟨k,hk,h⟩ := physical_trial (a := a) hb hs
  refine ⟨k,hk,?_⟩
  rw [h]
  simp only [result,nextRoot,plus_spec hb,mulW_spec hb hb hs]
  split <;> rfl

theorem exact_source_sqrtSucc (w a n r : ℕ) :
    (sqrtScan w a (n+1) r).1=(sqrtScan w a n (nextRoot w a r n)).1 := rfl

end Patience.Orders.Query.SqrtTrialMachine
