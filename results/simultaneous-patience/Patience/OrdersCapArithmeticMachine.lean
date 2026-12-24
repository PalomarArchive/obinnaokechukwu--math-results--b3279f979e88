module
public import Patience.OrdersCapWidthMachines
public import Patience.OrdersDivisionMachineInput

/-! # Literal checked physical arithmetic surrounding capRun
Constants are emitted one bit at a time at the operand width. The
original addition, conditional and schoolbook machines are reused,
and the last quotient is the actual source pairAddress division by 2.
All remaining occupied banks are explicit fields of the terminal result.
-/
@[expose] public section
namespace Patience.Orders.Query.CapArithmeticMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Literal := SpanWordTransformMachine.Config
abbrev Packet := SpanPacketMachine.Config
abbrev Sub := ConditionalMachine.Config
abbrev Add := AdditionMachine.Config
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config
abbrev Width := CapWidthMachine.Config
abbrev Divide := DivisionMachine.Config

inductive Mode | minus3 | scale4 | add1 | minus1 | half2
deriving DecidableEq, Repr, Fintype

def literal : Mode → Fin 32
  | .minus3 => 3
  | .scale4 => 4
  | .add1 | .minus1 => 1
  | .half2 => 2

structure Result where
  source : Word
  literal : Word
  extra : Word
  count : List Unit
  out : Word
deriving DecidableEq, Repr

inductive Config
  | literal (m : Mode) (c : Literal)
  | packet (add : Bool) (c : Packet)
  | subtract (input literal : Word) (c : Sub)
  | mask (input literal : Word) (c : Literal)
  | add (input literal : Word) (c : Add)
  | scaleWire (input : Word) (c : Wire)
  | scale (literal : Word) (c : Mul)
  | denom (input : Word) (c : Width)
  | halfWire (denom : Word) (width : List Unit) (c : Wire)
  | divide (input : Word) (width : List Unit) (c : Divide)
  | done (r : Result)
deriving DecidableEq, Repr

abbrev Control := (Mode × SpanWordTransformMachine.Phase) ⊕
  ((Bool × SpanPacketMachine.Control) ⊕
  (ConditionalMachine.Control ⊕ (SpanWordTransformMachine.Phase ⊕ (AdditionMachine.Control ⊕
  (SqrtSquareWireMachine.Phase ⊕ ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕
  ((CapWidthMachine.Phase × Fin 4) ⊕ (SqrtSquareWireMachine.Phase ⊕
  ((DivisionMachine.Phase × ConditionalMachine.Control) ⊕ Unit)))))))))

def control : Config → Control
  | .literal m c => .inl (m,c.pc)
  | .packet a c => .inr (.inl (a,SpanPacketMachine.control c))
  | .subtract _ _ c => .inr (.inr (.inl c.pc))
  | .mask _ _ c => .inr (.inr (.inr (.inl c.pc)))
  | .add _ _ c => .inr (.inr (.inr (.inr (.inl c.pc))))
  | .scaleWire _ c => .inr (.inr (.inr (.inr (.inr (.inl c.pc)))))
  | .scale _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inl (c.pc,c.sub.pc)))))))
  | .denom _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c.pc,c.bump))))))))
  | .halfWire _ _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c.pc))))))))
  | .divide _ _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c.pc,c.sub.pc))))))))))
  | .done _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))

def step : Config → Config
  | .literal m c =>
    match c with
    | ⟨.done,x,[],[],d⟩ =>
      match m with
      | .minus3 | .minus1 => .packet false (SpanPacketMachine.start false x d)
      | .add1 => .packet true (SpanPacketMachine.start false x d)
      | .scale4 => .scaleWire x (SqrtSquareWireMachine.start d)
      | .half2 => .denom x (CapWidthMachine.start 1 d)
    | _ => .literal m (SpanWordTransformMachine.step c)
  | .packet m c =>
    match c with
    | ⟨.done,_,x,d,[],[],[],p⟩ =>
      if m then .add x d (AdditionMachine.start p) else .subtract x d (ConditionalMachine.start p)
    | _ => .packet m (SpanPacketMachine.step c)
  | .subtract x d c =>
    match c with
    | ⟨.done,[],[],[],b::xs⟩ => .mask x d (SpanWordTransformMachine.start (.mask b) xs)
    | _ => .subtract x d (ConditionalMachine.step c)
  | .mask x d c =>
    match c with
    | ⟨.done,s,[],[],out⟩ => .done ⟨x,d,s,[],out⟩
    | _ => .mask x d (SpanWordTransformMachine.step c)
  | .add x d c =>
    match c with
    | ⟨.done,[],[],out⟩ => .done ⟨x,d,[],[],out⟩
    | _ => .add x d (AdditionMachine.step c)
  | .scaleWire x c =>
    match c with
    | ⟨.done,d,[],rev⟩ => .scale d (MultiplicationMachine.start rev x)
    | _ => .scaleWire x (SqrtSquareWireMachine.step c)
  | .scale d c =>
    match c with
    | ⟨.done,[],x,out,[],[],⟨.done,[],[],[]⟩⟩ => .done ⟨x,d,[],[],out⟩
    | _ => .scale d (MultiplicationMachine.step c)
  | .denom x c =>
    match c with
    | ⟨.done,_,[],[],d,w⟩ => .halfWire d w (SqrtSquareWireMachine.start x)
    | _ => .denom x (CapWidthMachine.step c)
  | .halfWire d w c =>
    match c with
    | ⟨.done,x,[],rev⟩ => .divide x w (DivisionMachine.start rev d)
    | _ => .halfWire d w (SqrtSquareWireMachine.step c)
  | .divide x w c =>
    match c with
    | ⟨.done,[],d,out,r,[],[],⟨.done,[],[],[],[]⟩⟩ => .done ⟨x,d,r,w,out⟩
    | _ => .divide x w (DivisionMachine.step c)
  | .done r => .done r

def start (m : Mode) (x : Word) : Config :=
  .literal m (SpanWordTransformMachine.start (.literal (literal m)) x)

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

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

theorem literal_lift (m : Mode) (n : ℕ) (q z : Literal)
    (h : SpanWordTransformMachine.run n q=z) : Within n (.literal m q) (.literal m z) := by
  refine lift (.literal m) SpanWordTransformMachine.run SpanWordTransformMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,s,r,o⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem packet_lift (m : Bool) (n : ℕ) (q z : Packet)
    (h : SpanPacketMachine.run n q=z) : Within n (.packet m q) (.packet m z) := by
  refine lift (.packet m) SpanPacketMachine.run SpanPacketMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanPacketMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,b,x,y,l,r,rev,out⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem subtract_lift (x d : Word) (n : ℕ) (q z : Sub)
    (h : ConditionalMachine.run n q=z) : Within n (.subtract x d q) (.subtract x d z) := by
  refine lift (.subtract x d) ConditionalMachine.run ConditionalMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [ConditionalMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,s,r,o⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem mask_lift (x d : Word) (n : ℕ) (q z : Literal)
    (h : SpanWordTransformMachine.run n q=z) : Within n (.mask x d q) (.mask x d z) := by
  refine lift (.mask x d) SpanWordTransformMachine.run SpanWordTransformMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,s,r,o⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem add_lift (x d : Word) (n : ℕ) (q z : Add)
    (h : AdditionMachine.run n q=z) : Within n (.add x d q) (.add x d z) := by
  refine lift (.add x d) AdditionMachine.run AdditionMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [AdditionMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,acc,out⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem scaleWire_lift (x : Word) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.scaleWire x q) (.scaleWire x z) := by
  refine lift (.scaleWire x) SqrtSquareWireMachine.run SqrtSquareWireMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SqrtSquareWireMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,src,saved,rev⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem scale_lift (d : Word) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.scale d q) (.scale d z) := by
  refine lift (.scale d) MultiplicationMachine.run MultiplicationMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [MultiplicationMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,mul,fac,acc,sav,p,sub⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem denom_lift (x : Word) (n : ℕ) (q z : Width)
    (h : CapWidthMachine.run n q=z) : Within n (.denom x q) (.denom x z) := by
  refine lift (.denom x) CapWidthMachine.run CapWidthMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [CapWidthMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,b,src,sav,out,n⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem halfWire_lift (d : Word) (w : List Unit) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.halfWire d w q) (.halfWire d w z) := by
  refine lift (.halfWire d w) SqrtSquareWireMachine.run SqrtSquareWireMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SqrtSquareWireMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,src,saved,rev⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem divide_lift (x : Word) (w : List Unit) (n : ℕ) (q z : Divide)
    (h : DivisionMachine.run n q=z) : Within n (.divide x w q) (.divide x w z) := by
  refine lift (.divide x w) DivisionMachine.run DivisionMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [DivisionMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,xs,ds,q,r,save,p,sub⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)



private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

theorem make_literal (m : Mode) (w x : ℕ) :
    Within (SpanWordTransformMachine.price w) (start m (bits w x))
      (.literal m ⟨.done,bits w x,[],[],bits w (literal m).val⟩) := by
  have h := SpanWordTransformMachine.literal_input (literal m) (bits w x)
  simp only [bits_length] at h
  exact literal_lift m _ _ _ h

theorem make_packet (add : Bool) (w x d : ℕ) :
    Within (SpanPacketMachine.price false w) (.packet add (SpanPacketMachine.start false (bits w x) (bits w d)))
      (.packet add ⟨.done,false,bits w x,bits w d,[],[],[],
        ConditionalMachine.interleave (bits w x) (bits w d)⟩) := by
  have h := SpanPacketMachine.packet_input false (bits w x) (bits w d) (by simp [bits_length])
  simp only [bits_length,Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at h
  exact packet_lift add _ _ _ h

def minusMode (three : Bool) : Mode := if three then .minus3 else .minus1

theorem physical_minus (three : Bool) {w x : ℕ} (hx : x<2^w)
    (hd : (literal (minusMode three)).val<2^w) :
    let m := minusMode three
    let d := (literal m).val
    let trial := if x<d then x else x-d
    Within (35*w+18) (start m (bits w x))
      (.done ⟨bits w x,bits w d,bits w trial,[],bits w (x-d)⟩) := by
  let m := minusMode three
  let d := (literal m).val
  let trial := if x<d then x else x-d
  let ge := decide (d≤x)
  let packet := ConditionalMachine.interleave (bits w x) (bits w d)
  have e0 : step (.literal m ⟨.done,bits w x,[],[],bits w d⟩)=
    .packet false (SpanPacketMachine.start false (bits w x) (bits w d)) := by cases three <;> rfl
  have e1 : step (.packet false ⟨.done,false,bits w x,bits w d,[],[],[],packet⟩)=
    .subtract (bits w x) (bits w d) (ConditionalMachine.start packet) := rfl
  have hp := subtract_lift (bits w x) (bits w d) _ _ _ (ConditionalMachine.io_correct w x d hx hd).2
  have e2 : step (.subtract (bits w x) (bits w d) ⟨.done,[],[],[],ge::bits w trial⟩)=
      .mask (bits w x) (bits w d) (SpanWordTransformMachine.start (.mask ge) (bits w trial)) := rfl
  have hmask : (if ge then bits w trial else List.replicate (bits w trial).length false)=bits w (x-d) := by
    by_cases h : d ≤ x
    · simp [ge,trial,h,show ¬ (x<d) by omega]
    · simp [ge,h,bits_length,←bits_zero,Nat.sub_eq_zero_of_le (by omega : x≤d)]
  have hm := SpanWordTransformMachine.mask_input ge (bits w trial)
  rw [hmask,bits_length] at hm
  have he := mask_lift (bits w x) (bits w d) _ _ _ hm
  have e3 : step (.mask (bits w x) (bits w d) ⟨.done,bits w trial,[],[],bits w (x-d)⟩)=
    .done ⟨bits w x,bits w d,bits w trial,[],bits w (x-d)⟩ := rfl
  have hp0 := join (join (make_literal m w x) (one e0)) (make_packet false w x d)
  have hp1 := join (join (join hp0 (one e1)) hp) (one e2)
  have h := join (join hp1 he) (one e3)
  simpa only [SpanWordTransformMachine.price,SpanPacketMachine.price,Bool.false_eq_true,ite_false,
    show 7*w+3+1+(14*w+5)+1+(7*w+3)+1+(7*w+3)+1=35*w+18 by omega] using h

theorem physical_add1 {w x : ℕ} (h : x+1<2^w) :
    Within (26*w+13) (start .add1 (bits w x))
      (.done ⟨bits w x,bits w 1,[],[],bits w (x+1)⟩) := by
  let packet := ConditionalMachine.interleave (bits w x) (bits w 1)
  have e0 : step (.literal .add1 ⟨.done,bits w x,[],[],bits w 1⟩)=
    .packet true (SpanPacketMachine.start false (bits w x) (bits w 1)) := rfl
  have e1 : step (.packet true ⟨.done,false,bits w x,bits w 1,[],[],[],packet⟩)=
    .add (bits w x) (bits w 1) (AdditionMachine.start packet) := rfl
  have h2 := add_lift (bits w x) (bits w 1) _ _ _ (AdditionMachine.io_correct w x 1 h).2
  have e2 : step (.add (bits w x) (bits w 1) ⟨.done,[],[],bits w (x+1)⟩)=
    .done ⟨bits w x,bits w 1,[],[],bits w (x+1)⟩ := rfl
  have hp := join (join (make_literal .add1 w x) (one e0)) (make_packet true w x 1)
  have hp' := join (join (join hp (one e1)) h2) (one e2)
  simpa only [SpanWordTransformMachine.price,SpanPacketMachine.price,Bool.false_eq_true,ite_false,
    show 7*w+3+1+(14*w+5)+1+(5*w+2)+1=26*w+13 by omega] using hp'

theorem physical_scale4 {w x : ℕ} (h4 : 4<2^w) (hx : x<2^w) (hf : 4*x<2^w) :
    Within (20*w^2+29*w+11) (start .scale4 (bits w x))
      (.done ⟨bits w x,bits w 4,[],[],bits w (4*x)⟩) := by
  have e0 : step (.literal .scale4 ⟨.done,bits w x,[],[],bits w 4⟩)=
    .scaleWire (bits w x) (SqrtSquareWireMachine.start (bits w 4)) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires (bits w 4)
  simp only [bits_length] at hw
  have hp := scaleWire_lift (bits w x) _ _ _ hw
  have e1 : step (.scaleWire (bits w x) ⟨.done,bits w 4,[],(bits w 4).reverse⟩)=
    .scale (bits w 4) (MultiplicationMachine.start (bits w 4).reverse (bits w x)) := rfl
  have hm := scale_lift (bits w 4) _ _ _ (MultiplicationMachine.mulW_input_value w 4 x h4 hx hf)
  have e2 : step (.scale (bits w 4) ⟨.done,[],bits w x,bits w (4*x),[],[],MultiplicationMachine.cleanInner⟩)=
    .done ⟨bits w x,bits w 4,[],[],bits w (4*x)⟩ := rfl
  have h := join (join (join (join (join (make_literal .scale4 w x) (one e0)) hp) (one e1)) hm) (one e2)
  simpa only [SpanWordTransformMachine.price,SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price,
    show 7*w+3+1+(5*w+2)+1+(20*w^2+17*w+3)+1=20*w^2+29*w+11 by omega] using h

theorem physical_half {w x : ℕ} (h2 : 2<2^w) (hx : x<2^w) :
    Within (22*w^2+59*w+22) (start .half2 (bits w x))
      (.done ⟨bits w x,bits (w+1) 2,bits (w+1) (x%2),List.replicate (w+1) (),bits w (x/2)⟩) := by
  let d := bits (w+1) 2
  let t := List.replicate (w+1) ()
  have e0 : step (.literal .half2 ⟨.done,bits w x,[],[],bits w 2⟩)=
    .denom (bits w x) (CapWidthMachine.start 1 (bits w 2)) := rfl
  have hp := denom_lift (bits w x) _ _ _ (CapWidthMachine.widens 1 h2)
  have e1 : step (.denom (bits w x) ⟨.done,1,[],[],d,t⟩)=
    .halfWire d t (SqrtSquareWireMachine.start (bits w x)) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires (bits w x)
  simp only [bits_length] at hw
  have h1 := halfWire_lift d t _ _ _ hw
  have e2 : step (.halfWire d t ⟨.done,bits w x,[],(bits w x).reverse⟩)=
    .divide (bits w x) t (DivisionMachine.start (bits w x).reverse d) := rfl
  have hd := DivisionMachine.quotient_remainder_input_correct w 2 (by decide) h2 (bits w x)
  simp only [bits_length,value_bits hx] at hd
  have h3 := divide_lift (bits w x) t _ _ _ hd
  have e3 : step (.divide (bits w x) t
      ⟨.done,[],d,bits w (x/2),bits (w+1) (x%2),[],[],DivisionMachine.cleanInner⟩)=
    .done ⟨bits w x,d,bits (w+1) (x%2),t,bits w (x/2)⟩ := rfl
  have h := join (join (join (join (join (join (join (make_literal .half2 w x) (one e0)) hp)
      (one e1)) h1) (one e2)) h3) (one e3)
  simpa only [SpanWordTransformMachine.price,CapWidthMachine.price,SqrtSquareWireMachine.price,
    DivisionMachine.sameWidth_price,show (1 : Fin 4).val=1 from rfl,
    show 7*w+3+1+(5*w+2*1+3)+1+(5*w+2)+1+(22*w^2+42*w+8)+1=22*w^2+59*w+22 by omega] using h

end Patience.Orders.Query.CapArithmeticMachine
