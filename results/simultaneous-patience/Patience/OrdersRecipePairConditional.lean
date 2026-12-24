module
public import Patience.OrdersRecipeSquareShapeMachine

/-! # Physical conditional subtraction on separately owned words
Build the input packet by counted transitions, run the actual conditional circuit,
and separate its finite comparison flag from the output word without copying a bank. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePairConditional

open Patience.Orders.Binary
abbrev Word := List Bool

structure Output where
  left : Word
  right : Word
  difference : Word
  ge : Bool
deriving DecidableEq, Repr

inductive Config
  | packet (c : SpanPacketMachine.Config)
  | trial (x y : Word) (c : ConditionalMachine.Config)
  | done (r : Output)
deriving DecidableEq, Repr

abbrev Control := SpanPacketMachine.Control ⊕ (ConditionalMachine.Control ⊕ Bool)

def control : Config → Control
  | .packet c => .inl (SpanPacketMachine.control c)
  | .trial _ _ c => .inr (.inl c.pc)
  | .done r => .inr (.inr r.ge)

def step : Config → Config
  | .packet ⟨.done,_,x,y,[],[],[],p⟩ => .trial x y (ConditionalMachine.start p)
  | .packet c => .packet (SpanPacketMachine.step c)
  | .trial x y ⟨.done,[],[],[],f::p⟩ => .done ⟨x,y,p,f⟩
  | .trial x y c => .trial x y (ConditionalMachine.step c)
  | .done r => .done r

def start (x y : Word) : Config := .packet (SpanPacketMachine.start false x y)

def result : Config → Option Output
  | .done r => some r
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

theorem packet_lift (n : ℕ) (a z : SpanPacketMachine.Config)
    (h : SpanPacketMachine.run n a=z) : Within n (.packet a) (.packet z) := by
  let stop : SpanPacketMachine.Config → Prop := fun c => ∃ b x y p, c=⟨.done,b,x,y,[],[],[],p⟩
  refine lift .packet SpanPacketMachine.run SpanPacketMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨b,x,y,p,rfl⟩; rfl
  · intro c hc
    rcases c with ⟨pc,b,x,y,t,u,v,p⟩
    cases pc <;> try rfl
    cases t <;> cases u <;> cases v <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

theorem trial_lift (x y : Word) (n : ℕ) (a z : ConditionalMachine.Config)
    (h : ConditionalMachine.run n a=z) : Within n (.trial x y a) (.trial x y z) := by
  let stop : ConditionalMachine.Config → Prop := fun c => ∃ b p, c=⟨.done,[],[],[],b::p⟩
  refine lift (.trial x y) ConditionalMachine.run ConditionalMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n a z h
  · rintro c ⟨b,p,rfl⟩; rfl
  · intro c hc
    rcases c with ⟨pc,i,a,b,o⟩
    cases pc <;> try rfl
    cases i <;> cases a <;> cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

def price (w : ℕ) : ℕ := 21*w+10

theorem physical_conditional {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) :
    Within (price w) (start (bits w x) (bits w y))
      (.done ⟨bits w x,bits w y,bits w (conditional w x y).1.1,(conditional w x y).1.2⟩) := by
  let a := bits w x
  let b := bits w y
  let p := ConditionalMachine.interleave a b
  let t := if x<y then x else x-y
  let ok := decide (y≤x)
  have hp := SpanPacketMachine.packet_input false a b (by simp [a,b,bits_length])
  simp only [a,b,bits_length,SpanPacketMachine.price,Bool.false_eq_true,ite_false,
    List.replicate_zero,List.append_nil] at hp
  have H0 := packet_lift _ _ _ hp
  have e0 : step (.packet ⟨.done,false,a,b,[],[],[],p⟩)=.trial a b (ConditionalMachine.start p) := rfl
  have H1 := trial_lift a b _ _ _ (ConditionalMachine.io_correct w x y hx hy).2
  have e1 : step (.trial a b ⟨.done,[],[],[],ok::bits w t⟩)=.done ⟨a,b,bits w t,ok⟩ := rfl
  have H := join (join (join H0 (one e0)) H1) (one e1)
  simpa only [start,a,b,t,ok,conditional_spec hx hy,show 14*w+5+1+(7*w+3)+1=price w by unfold price; omega] using H

end Patience.Orders.Query.RecipePairConditional
