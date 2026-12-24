module
public import Patience.OrdersRecipePairConditional

/-! # Physical prefix of labelRun
Evaluate the actual 0/i and 1/i conditional branches, stopping at the two
boundary labels. Otherwise construct literal 2 and run the original saturated
offset operation. Terminated scratch is kept in distinct banks. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLabelPrefixMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Literal := SpanWordTransformMachine.Config
abbrev Cond := RecipePairConditional.Config
abbrev Pair := RecipeBinaryPairArithmetic.Config

inductive Prefix where
  | outside | left | offset (v : Word)
deriving DecidableEq, Repr

structure Save where
  zero : Word := []
  ztrial : Word := []
  one : Word := []
  otrial : Word := []
deriving DecidableEq, Repr

inductive Config
  | literal0 (c : Literal)
  | test0 (c : Cond)
  | literal1 (f : Save) (c : Literal)
  | test1 (f : Save) (c : Cond)
  | literal2 (f : Save) (c : Literal)
  | subtract (f : Save) (c : Pair)
  | out (r : RecipePairConditional.Output)
  | left (f : Save) (r : RecipePairConditional.Output)
  | done (f : Save) (r : RecipeBinaryPairArithmetic.Result)
deriving DecidableEq, Repr

abbrev Control := SpanWordTransformMachine.Phase ⊕ (RecipePairConditional.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ (RecipePairConditional.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ (RecipeBinaryPairArithmetic.Control ⊕ Fin 3)))))

def control : Config → Control
  | .literal0 c => .inl c.pc
  | .test0 c => .inr (.inl (RecipePairConditional.control c))
  | .literal1 _ c => .inr (.inr (.inl c.pc))
  | .test1 _ c => .inr (.inr (.inr (.inl (RecipePairConditional.control c))))
  | .literal2 _ c => .inr (.inr (.inr (.inr (.inl c.pc))))
  | .subtract _ c => .inr (.inr (.inr (.inr (.inr (.inl (RecipeBinaryPairArithmetic.control c))))))
  | .out _ => .inr (.inr (.inr (.inr (.inr (.inr 0)))))
  | .left .. => .inr (.inr (.inr (.inr (.inr (.inr 1)))))
  | .done .. => .inr (.inr (.inr (.inr (.inr (.inr 2)))))

def step : Config → Config
  | .literal0 ⟨.done,i,[],[],z⟩ => .test0 (RecipePairConditional.start z i)
  | .literal0 c => .literal0 (SpanWordTransformMachine.step c)
  | .test0 (.done r) =>
    if r.ge then .out r else
      .literal1 ⟨r.left,r.difference,[],[]⟩ (SpanWordTransformMachine.start (.literal 1) r.right)
  | .test0 c => .test0 (RecipePairConditional.step c)
  | .literal1 f ⟨.done,i,[],[],o⟩ => .test1 f (RecipePairConditional.start o i)
  | .literal1 f c => .literal1 f (SpanWordTransformMachine.step c)
  | .test1 f (.done r) =>
    if r.ge then .left f r else
      .literal2 {f with one := r.left, otrial := r.difference}
        (SpanWordTransformMachine.start (.literal 2) r.right)
  | .test1 f c => .test1 f (RecipePairConditional.step c)
  | .literal2 f ⟨.done,i,[],[],t⟩ => .subtract f (RecipeBinaryPairArithmetic.start .minus i t)
  | .literal2 f c => .literal2 f (SpanWordTransformMachine.step c)
  | .subtract f (.done r) => .done f r
  | .subtract f c => .subtract f (RecipeBinaryPairArithmetic.step c)
  | q => q

def start (i : Word) : Config := .literal0 (SpanWordTransformMachine.start (.literal 0) i)

def result : Config → Option Prefix
  | .out _ => some .outside
  | .left .. => some .left
  | .done _ r => some (.offset r.out)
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

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem literal_lift (f : Literal → Config)
    (drive : ∀ c, (¬∃ t a, c=⟨.done,t,[],[],a⟩) → step (f c)=f (SpanWordTransformMachine.step c))
    (n : ℕ) (q z : Literal) (h : SpanWordTransformMachine.run n q=z) : Within n (f q) (f z) :=
  lift f SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩; rfl) drive n q z h

theorem cond_lift (f : Cond → Config)
    (drive : ∀ c, (¬∃ r, c=.done r) → step (f c)=f (RecipePairConditional.step c))
    (n : ℕ) (q z : Cond) (h : RecipePairConditional.Within n q z) : Within n (f q) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipePairConditional.run RecipePairConditional.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩;rfl) drive k q z he)

theorem sub_lift (f : Save) (n : ℕ) (q z : Pair) (h : RecipeBinaryPairArithmetic.Within n q z) :
    Within n (.subtract f q) (.subtract f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.subtract f) RecipeBinaryPairArithmetic.run RecipeBinaryPairArithmetic.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k q z he)

def price (w : ℕ) : ℕ := 91*w+62

def sourcePrefix (w i : ℕ) : Prefix :=
  if (conditional w 0 i).1.2 then .outside
  else if (conditional w 1 i).1.2 then .left
  else .offset (bits w (minusW w i 2).1)

theorem physical_prefix {w i : ℕ} (hi : i<2^w) (h2 : 2<2^w) :
    ∃ z, Within (price w) (start (bits w i)) z ∧ result z=some (sourcePrefix w i) := by
  let x := bits w i
  let z := bits w 0
  let o := bits w 1
  let t := bits w 2
  let eZ : RecipePairConditional.Output := ⟨z,x,z,decide (i≤0)⟩
  let eO : RecipePairConditional.Output := ⟨o,x,bits w (if 1 < i then 1 else 1-i),decide (i≤1)⟩
  let fZ : Save := ⟨z,z,[],[]⟩
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have l0 := SpanWordTransformMachine.literal_input 0 x
  simp only [x,bits_length] at l0
  have L0 := literal_lift .literal0 (by
    intro c hc; rcases c with ⟨pc,i,a,b,o⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) _ _ _ l0
  have E0 : step (.literal0 ⟨.done,x,[],[],z⟩)=.test0 (RecipePairConditional.start z x) := rfl
  have C0 := RecipePairConditional.physical_conditional h0 hi
  rw [conditional_spec h0 hi] at C0
  have C0' : RecipePairConditional.Within (RecipePairConditional.price w)
      (RecipePairConditional.start z x) (.done eZ) := by
    simpa only [eZ,x,z,Nat.zero_sub,ite_self] using C0
  have H0 := join (join L0 (one E0)) (cond_lift .test0
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) _ _ _ C0')
  by_cases c0 : i≤0
  · have E : step (.test0 (.done eZ))=.out eZ := by simp [step,eZ,c0]
    refine ⟨.out eZ,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price; omega)
      (join H0 (one E)),?_⟩
    simp [result,sourcePrefix,conditional_spec h0 hi,c0]
  have E1 : step (.test0 (.done eZ))=.literal1 fZ (SpanWordTransformMachine.start (.literal 1) x) := by
    simp [step,eZ,fZ,c0]
  have l1 := SpanWordTransformMachine.literal_input 1 x
  simp only [x,bits_length] at l1
  have L1 := literal_lift (.literal1 fZ) (by
    intro c hc; rcases c with ⟨pc,i,a,b,o⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) _ _ _ l1
  have E2 : step (.literal1 fZ ⟨.done,x,[],[],o⟩)=.test1 fZ (RecipePairConditional.start o x) := rfl
  have C1 := RecipePairConditional.physical_conditional h1 hi
  rw [conditional_spec h1 hi] at C1
  have H1 := join (join (join (join H0 (one E1)) L1) (one E2)) (cond_lift (.test1 fZ)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) _ _ _ C1)
  by_cases c1 : i≤1
  · have E : step (.test1 fZ (.done eO))=.left fZ eO := by simp [step,eO,c1]
    refine ⟨.left fZ eO,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price; omega)
      (join H1 (one E)),?_⟩
    simp [result,sourcePrefix,conditional_spec h0 hi,conditional_spec h1 hi,c0,c1]
  let fO : Save := {fZ with one := eO.left, otrial := eO.difference}
  have E3 : step (.test1 fZ (.done eO))=.literal2 fO (SpanWordTransformMachine.start (.literal 2) x) := by
    simp [step,eO,fO,c1]
  have l2 := SpanWordTransformMachine.literal_input 2 x
  simp only [x,bits_length] at l2
  have L2 := literal_lift (.literal2 fO) (by
    intro c hc; rcases c with ⟨pc,i,a,b,o⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) _ _ _ l2
  have E4 : step (.literal2 fO ⟨.done,x,[],[],t⟩)=.subtract fO (RecipeBinaryPairArithmetic.start .minus x t) := rfl
  let d : RecipeBinaryPairArithmetic.Result := ⟨x,t,bits w (if i < 2 then i else i-2),[],bits w (i-2)⟩
  have E5 : step (.subtract fO (.done d))=.done fO d := rfl
  have H2 := join (join (join (join (join H1 (one E3)) L2) (one E4))
    (sub_lift fO _ _ _ (RecipeBinaryPairArithmetic.physical_minus hi h2))) (one E5)
  refine ⟨.done fO d,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price; omega) H2,?_⟩
  simp [result,sourcePrefix,conditional_spec h0 hi,conditional_spec h1 hi,minusW_spec hi h2,c0,c1,d]

end Patience.Orders.Query.RecipeLabelPrefixMachine
