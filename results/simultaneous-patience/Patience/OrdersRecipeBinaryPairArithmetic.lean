module
public import Patience.OrdersCapArithmeticMachine

/-! # Actual source geometry plus and saturating minus on two stored words
The paid packet builder preserves both operands, then the actual
addition or conditional subtraction runs. The subtraction result is
physically masked as in source minusW. Variable operands are not
treated as prewired or assumed to share their storage. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeBinaryPairArithmetic

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Result := CapArithmeticMachine.Result

inductive Mode | plus | minus
deriving DecidableEq, Repr, Fintype

inductive Config
  | packet (m : Mode) (c : SpanPacketMachine.Config)
  | add (x y : Word) (c : AdditionMachine.Config)
  | sub (x y : Word) (c : ConditionalMachine.Config)
  | mask (x y : Word) (c : SpanWordTransformMachine.Config)
  | done (r : Result)
deriving DecidableEq, Repr

abbrev Control := (Mode × SpanPacketMachine.Control) ⊕
  (AdditionMachine.Control ⊕ (ConditionalMachine.Control ⊕ (SpanWordTransformMachine.Phase ⊕ Unit)))

def control : Config → Control
  | .packet m c => .inl (m,SpanPacketMachine.control c)
  | .add _ _ c => .inr (.inl c.pc)
  | .sub _ _ c => .inr (.inr (.inl c.pc))
  | .mask _ _ c => .inr (.inr (.inr (.inl c.pc)))
  | .done _ => .inr (.inr (.inr (.inr ())))

def step : Config → Config
  | .packet .plus ⟨.done,_,x,y,[],[],[],p⟩ => .add x y (AdditionMachine.start p)
  | .packet .minus ⟨.done,_,x,y,[],[],[],p⟩ => .sub x y (ConditionalMachine.start p)
  | .packet m c => .packet m (SpanPacketMachine.step c)
  | .add x y ⟨.done,[],[],s⟩ => .done ⟨x,y,[],[],s⟩
  | .add x y c => .add x y (AdditionMachine.step c)
  | .sub x y ⟨.done,[],[],[],b::p⟩ => .mask x y (SpanWordTransformMachine.start (.mask b) p)
  | .sub x y c => .sub x y (ConditionalMachine.step c)
  | .mask x y ⟨.done,p,[],[],out⟩ => .done ⟨x,y,p,[],out⟩
  | .mask x y c => .mask x y (SpanWordTransformMachine.step c)
  | .done r => .done r

def start (m : Mode) (x y : Word) : Config := .packet m (SpanPacketMachine.start false x y)

def result : Config → Option Word
  | .done r => some r.out
  | _ => none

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

theorem packet_lift (m : Mode) (n : ℕ) (a z : SpanPacketMachine.Config)
    (h : SpanPacketMachine.run n a=z) : Within n (.packet m a) (.packet m z) := by
  let stop : SpanPacketMachine.Config → Prop := fun c => ∃ b x y p, c=⟨.done,b,x,y,[],[],[],p⟩
  refine lift (.packet m) SpanPacketMachine.run SpanPacketMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨b,x,y,p,rfl⟩; rfl
  · intro c hc
    rcases c with ⟨pc,b,x,y,t,u,v,p⟩
    cases m <;> cases pc <;> try rfl
    all_goals cases t <;> cases u <;> cases v <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

theorem add_lift (x y : Word) (n : ℕ) (a z : AdditionMachine.Config)
    (h : AdditionMachine.run n a=z) : Within n (.add x y a) (.add x y z) := by
  let stop : AdditionMachine.Config → Prop := fun c => ∃ p, c=⟨.done,[],[],p⟩
  refine lift (.add x y) AdditionMachine.run AdditionMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨p,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨pc,i,a,o⟩
    cases pc <;> try rfl
    cases i <;> cases a <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem sub_lift (x y : Word) (n : ℕ) (a z : ConditionalMachine.Config)
    (h : ConditionalMachine.run n a=z) : Within n (.sub x y a) (.sub x y z) := by
  let stop : ConditionalMachine.Config → Prop := fun c => ∃ b p, c=⟨.done,[],[],[],b::p⟩
  refine lift (.sub x y) ConditionalMachine.run ConditionalMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨b,p,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨pc,i,a,b,o⟩
    cases pc <;> try rfl
    cases i <;> cases a <;> cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem mask_lift (x y : Word) (n : ℕ) (a z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run n a=z) : Within n (.mask x y a) (.mask x y z) := by
  let stop : SpanWordTransformMachine.Config → Prop := fun c => ∃ s o, c=⟨.done,s,[],[],o⟩
  refine lift (.mask x y) SpanWordTransformMachine.run SpanWordTransformMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨s,o,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨pc,i,a,b,o⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem physical_packet (m : Mode) (w x y : ℕ) :
    Within (14*w+5) (start m (bits w x) (bits w y))
      (.packet m ⟨.done,false,bits w x,bits w y,[],[],[],
        ConditionalMachine.interleave (bits w x) (bits w y)⟩) := by
  have h := SpanPacketMachine.packet_input false (bits w x) (bits w y) (by simp only [bits_length])
  simp only [bits_length,SpanPacketMachine.price,Bool.false_eq_true,ite_false,
    List.replicate_zero,List.append_nil] at h
  exact packet_lift m _ _ _ h

theorem physical_plus {w x y : ℕ} (h : x+y<2^w) :
    Within (19*w+9) (start .plus (bits w x) (bits w y))
      (.done ⟨bits w x,bits w y,[],[],bits w (x+y)⟩) := by
  let a := bits w x
  let b := bits w y
  let packet := ConditionalMachine.interleave a b
  have e0 : step (.packet .plus ⟨.done,false,a,b,[],[],[],packet⟩)=.add a b (AdditionMachine.start packet) := rfl
  have h0 := add_lift a b _ _ _ (AdditionMachine.io_correct w x y h).2
  have e1 : step (.add a b ⟨.done,[],[],bits w (x+y)⟩)=.done ⟨a,b,[],[],bits w (x+y)⟩ := rfl
  have H := join (join (join (physical_packet .plus w x y) (one e0)) h0) (one e1)
  simpa only [a,b,show 14*w+5+1+(5*w+2)+1=19*w+9 by omega] using H

theorem physical_minus {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) :
    let trial := if x<y then x else x-y
    Within (28*w+14) (start .minus (bits w x) (bits w y))
      (.done ⟨bits w x,bits w y,bits w trial,[],bits w (x-y)⟩) := by
  let a := bits w x
  let b := bits w y
  let t := if x<y then x else x-y
  let ok := decide (y≤x)
  let p := ConditionalMachine.interleave a b
  have e0 : step (.packet .minus ⟨.done,false,a,b,[],[],[],p⟩)=.sub a b (ConditionalMachine.start p) := rfl
  have h0 := sub_lift a b _ _ _ (ConditionalMachine.io_correct w x y hx hy).2
  have e1 : step (.sub a b ⟨.done,[],[],[],ok::bits w t⟩)=
    .mask a b (SpanWordTransformMachine.start (.mask ok) (bits w t)) := rfl
  have hm : (if ok then bits w t else List.replicate (bits w t).length false)=bits w (x-y) := by
    by_cases h : y≤x
    · simp [ok,t,h,show ¬(x<y) by omega]
    · simp [ok,h,bits_length,←DivisionMachine.bits_zero,Nat.sub_eq_zero_of_le (by omega : x≤y)]
  have hm' := SpanWordTransformMachine.mask_input ok (bits w t)
  rw [hm,bits_length] at hm'
  have h1 := mask_lift a b _ _ _ hm'
  have e2 : step (.mask a b ⟨.done,bits w t,[],[],bits w (x-y)⟩)=.done ⟨a,b,bits w t,[],bits w (x-y)⟩ := rfl
  have H := join (join (join (join (join (physical_packet .minus w x y) (one e0)) h0) (one e1)) h1) (one e2)
  simpa only [a,b,t,SpanWordTransformMachine.price,
    show 14*w+5+1+(7*w+3)+1+(7*w+3)+1=28*w+14 by omega] using H

end Patience.Orders.Query.RecipeBinaryPairArithmetic
