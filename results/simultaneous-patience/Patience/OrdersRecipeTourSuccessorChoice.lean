module
public import Patience.OrdersRecipeTourFirstMachine

/-! # The three physical source tests that select a successor branch
The first child writes one zero word; the same stored zero is moved to the
second test only if needed. The final comparison receives the same restored
physical i and j, without parked aliases. The result denotes the exact
computational branch, not the successor calculation itself. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourSuccessorChoice

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Lit := SpanWordTransformMachine.Config
abbrev Cond := RecipePairConditional.Config
abbrev Trial := RecipePairConditional.Output

inductive Choice
  | wrapJ (j : Word)
  | incrementI (i : Word)
  | keepI (i : Word)
  | wrapI (i : Word)
deriving DecidableEq, Repr

structure SaveBoth where
  zero : Word
  first : Word
  second : Word
deriving DecidableEq, Repr

inductive Config
  | literal (j : Word) (c : Lit)
  | testI (j : Word) (c : Cond)
  | testJ (i first : Word) (c : Cond)
  | testPair (f : SaveBoth) (c : Cond)
  | wrapJ (j : Word) (c : Trial)
  | incrementI (i first : Word) (c : Trial)
  | keepI (f : SaveBoth) (c : Trial)
  | wrapI (f : SaveBoth) (c : Trial)
deriving DecidableEq, Repr

abbrev Control := SpanWordTransformMachine.Phase ⊕ ((Fin 3 × RecipePairConditional.Control) ⊕ Fin 4)

def control : Config → Control
  | .literal _ c => .inl c.pc
  | .testI _ c => .inr (.inl (0,RecipePairConditional.control c))
  | .testJ _ _ c => .inr (.inl (1,RecipePairConditional.control c))
  | .testPair _ c => .inr (.inl (2,RecipePairConditional.control c))
  | .wrapJ .. => .inr (.inr 0)
  | .incrementI .. => .inr (.inr 1)
  | .keepI .. => .inr (.inr 2)
  | .wrapI .. => .inr (.inr 3)

def step : Config → Config
  | .literal j ⟨.done,i,[],[],z⟩ => .testI j (RecipePairConditional.start z i)
  | .literal j c => .literal j (SpanWordTransformMachine.step c)
  | .testI j (.done a) =>
    if a.ge then .wrapJ j a
    else .testJ a.right a.difference (RecipePairConditional.start a.left j)
  | .testI j c => .testI j (RecipePairConditional.step c)
  | .testJ i a (.done b) =>
    if b.ge then .incrementI i a b
    else .testPair ⟨b.left,a,b.difference⟩ (RecipePairConditional.start i b.right)
  | .testJ i a c => .testJ i a (RecipePairConditional.step c)
  | .testPair f (.done c) => if c.ge then .wrapI f c else .keepI f c
  | .testPair f c => .testPair f (RecipePairConditional.step c)
  | z => z

def start (i j : Word) : Config := .literal j (SpanWordTransformMachine.start (.literal 0) i)

def result : Config → Option Choice
  | .wrapJ j _ => some (.wrapJ j)
  | .incrementI i _ _ => some (.incrementI i)
  | .keepI _ c => some (.keepI c.left)
  | .wrapI _ c => some (.wrapI c.left)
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

theorem cond_lift (f : Cond → Config)
    (drive : ∀ c, (¬∃ r, c=.done r) → step (f c)=f (RecipePairConditional.step c))
    (n : ℕ) (q z : Cond) (h : RecipePairConditional.Within n q z) : Within n (f q) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipePairConditional.run RecipePairConditional.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩;rfl) drive k q z he)

theorem literal_lift (j : Word) {n : ℕ} {x z : Lit} (h : SpanWordTransformMachine.run n x=z) :
    Within n (.literal j x) (.literal j z) :=
  lift (.literal j) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,o,z⟩
        cases p <;> try rfl
        cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) n x z h

def price (w : ℕ) : ℕ := 70*w+37

def sourceChoice (w i j : ℕ) : Choice :=
  if (conditional w 0 i).1.2 then .wrapJ (bits w j)
  else if (conditional w 0 j).1.2 then .incrementI (bits w i)
  else if !(conditional w i j).1.2 then .keepI (bits w i)
  else .wrapI (bits w i)

theorem physical_choice {w i j : ℕ} (hi : i<2^w) (hj : j<2^w) :
    ∃ z, Within (price w) (start (bits w i) (bits w j)) z ∧
      result z=some (sourceChoice w i j) := by
  let x := bits w i
  let y := bits w j
  let z := bits w 0
  let a := conditional w 0 i
  let b := conditional w 0 j
  let c := conditional w i j
  let a' : Trial := ⟨z,x,bits w a.1.1,a.1.2⟩
  let b' : Trial := ⟨z,y,bits w b.1.1,b.1.2⟩
  let c' : Trial := ⟨x,y,bits w c.1.1,c.1.2⟩
  let f : SaveBoth := ⟨z,a'.difference,b'.difference⟩
  have hw : 0<2^w := by positivity
  have l := SpanWordTransformMachine.literal_input 0 x
  simp only [x,bits_length] at l
  have H0 := literal_lift y l
  have E0 : step (.literal y ⟨.done,x,[],[],z⟩)=.testI y (RecipePairConditional.start z x) := rfl
  have H1 := join (join H0 (one E0)) (cond_lift (.testI y)
    (by intro q h; cases q <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
    _ _ _ (RecipePairConditional.physical_conditional hw hi))
  by_cases ha : a.1.2
  · have E1 : step (.testI y (.done a'))=.wrapJ y a' := by simp [step,a',ha]
    refine ⟨_,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price;omega)
      (join H1 (one E1)),?_⟩
    simp only [a] at ha
    simp [sourceChoice,result,y,ha]
  · have E1 : step (.testI y (.done a'))=.testJ x a'.difference (RecipePairConditional.start z y) := by
      simp [step,a',ha]
    have H2 := join (join H1 (one E1)) (cond_lift (.testJ x a'.difference)
      (by intro q h; cases q <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
      _ _ _ (RecipePairConditional.physical_conditional hw hj))
    by_cases hb : b.1.2
    · have E2 : step (.testJ x a'.difference (.done b'))=.incrementI x a'.difference b' := by
        simp [step,b',hb]
      refine ⟨_,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price;omega)
        (join H2 (one E2)),?_⟩
      simp only [a,b] at ha hb
      simp [sourceChoice,result,x,ha,hb]
    · have E2 : step (.testJ x a'.difference (.done b'))=.testPair f (RecipePairConditional.start x y) := by
        simp [step,b',f,hb]
      have H3 := join (join H2 (one E2)) (cond_lift (.testPair f)
        (by intro q h; cases q <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
        _ _ _ (RecipePairConditional.physical_conditional hi hj))
      by_cases hc : c.1.2
      · have E3 : step (.testPair f (.done c'))=.wrapI f c' := by simp [step,c',hc]
        refine ⟨_,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price;omega)
          (join H3 (one E3)),?_⟩
        simp only [a,b,c] at ha hb hc
        simp [sourceChoice,result,c',x,ha,hb,hc]
      · have E3 : step (.testPair f (.done c'))=.keepI f c' := by simp [step,c',hc]
        refine ⟨_,widen (by unfold price SpanWordTransformMachine.price RecipePairConditional.price;omega)
          (join H3 (one E3)),?_⟩
        have hcf : c.1.2=false := Bool.eq_false_of_not_eq_true hc
        simp only [a,b,c] at ha hb hcf
        simp [sourceChoice,result,c',x,ha,hb,hcf]

end Patience.Orders.Query.RecipeTourSuccessorChoice
