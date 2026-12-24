module
public import Patience.OrdersRecipeGreedySuffixRecordsMachine
public import Patience.OrdersRecipeTwoPrefixRecordsMachine

/-! # Complete physical tensor-generator input from compact recipe
Widen the real workspace template, emit the physical unary two-prefix,
physically reverse the actual finite selected-digit tape, and emit
all selected suffix records. Each record's true width and degree are
regenerated. No supplied expanded factor list or record tape. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRecordStreamMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Digits := List (Fin 13)
abbrev Payload := List TensorStreamGenerator.Symbol

inductive Config
  | widen (count : Tape) (digits : Digits) (c : CapWidthMachine.Config)
  | prefix (width : Tape) (digits : Digits) (c : RecipeTwoPrefixRecordsMachine.Config)
  | reverse (width : Tape) (template : Word) (prefixWord : Payload) (c : RecipeDigitReverseMachine.Config)
  | suffix (width : Tape) (c : RecipeGreedySuffixRecordsMachine.Config)

abbrev Control := (CapWidthMachine.Phase × Fin 4) ⊕
  (RecipeTwoPrefixRecordsMachine.Control ⊕ (RecipeDigitReverseMachine.Phase ⊕ RecipeGreedySuffixRecordsMachine.Control))

def control : Config → Control
  | .widen _ _ c => .inl (c.pc,c.bump)
  | .prefix _ _ c => .inr (.inl (RecipeTwoPrefixRecordsMachine.control c))
  | .reverse _ _ _ c => .inr (.inr (.inl c.pc))
  | .suffix _ c => .inr (.inr (.inr (RecipeGreedySuffixRecordsMachine.control c)))

def step : Config → Config
  | .widen e d ⟨.done,_,[],[],t,w⟩ => .prefix w d (.ready e t [])
  | .widen e d c => .widen e d (CapWidthMachine.step c)
  | .prefix w d (.done t p) => .reverse w t p (RecipeDigitReverseMachine.start d)
  | .prefix w d c => .prefix w d (RecipeTwoPrefixRecordsMachine.step c)
  | .reverse w t p ⟨.done,[],d⟩ => .suffix w (.ready [] t d p)
  | .reverse w t p c => .reverse w t p (RecipeDigitReverseMachine.step c)
  | .suffix w c => .suffix w (RecipeGreedySuffixRecordsMachine.step c)

def start (e : Tape) (d : Digits) (t : Word) : Config := .widen e d (CapWidthMachine.start 1 t)

def result : Config → Option Payload
  | .suffix _ c => RecipeGreedySuffixRecordsMachine.result c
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

theorem widen_lift (e : Tape) (d : Digits) (k : ℕ) (q z : CapWidthMachine.Config)
    (h : CapWidthMachine.run k q=z) : Within k (.widen e d q) (.widen e d z) := by
  let stop : CapWidthMachine.Config → Prop := fun c => ∃ b a w, c=⟨.done,b,[],[],a,w⟩
  refine lift (.widen e d) CapWidthMachine.run CapWidthMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨b,a,w,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,b,i,s,a,w⟩
    cases pc <;> try rfl
    cases i <;> cases s <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem prefix_lift (w : Tape) (d : Digits) (k : ℕ) (q z : RecipeTwoPrefixRecordsMachine.Config)
    (h : RecipeTwoPrefixRecordsMachine.Within k q z) : Within k (.prefix w d q) (.prefix w d z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.prefix w d) RecipeTwoPrefixRecordsMachine.run RecipeTwoPrefixRecordsMachine.step
    (fun c => ∃ t x, c=.done t x) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,x,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem reverse_lift (w : Tape) (t : Word) (p : Payload) (k : ℕ) (q z : RecipeDigitReverseMachine.Config)
    (h : RecipeDigitReverseMachine.run k q=z) : Within k (.reverse w t p q) (.reverse w t p z) := by
  let stop : RecipeDigitReverseMachine.Config → Prop := fun c => ∃ d, c=⟨.done,[],d⟩
  refine lift (.reverse w t p) RecipeDigitReverseMachine.run RecipeDigitReverseMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨d,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,i,o⟩
    cases pc <;> try rfl
    cases i <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem suffix_run (w : Tape) (k : ℕ) (c : RecipeGreedySuffixRecordsMachine.Config) :
    run k (.suffix w c)=.suffix w (RecipeGreedySuffixRecordsMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w e : ℕ) (d : Digits) := CapWidthMachine.price 1 w+
  RecipeTwoPrefixRecordsMachine.price (w+1) e+RecipeGreedySuffixRecordsMachine.price (w+1) 0 d.reverse+
  2*d.length+4

theorem physical_record_stream (L R e : ℕ) (d : Digits) (hd : d.length≤L) (t : Word) (ht : t.length=W L R) :
    let w := W L R
    Within (price w e d) (start (List.replicate e ()) d t)
      (.suffix (List.replicate (w+1) ())
        (.done (List.replicate d.length ()) (t++[false])
          (TensorStreamGenerator.input w (List.replicate e Factor.two++RecipeGreedyTraceMachine.expand 0 d.reverse)))) := by
  let w := W L R
  let u := List.replicate (w+1) ()
  let ev := List.replicate e ()
  let p := TensorStreamGenerator.input w (List.replicate e Factor.two)
  let t' := t++[false]
  have ht' : t'.length=w+1 := by simp only [t',w,List.length_append,List.length_singleton,ht]
  have hw := CapWidthMachine.input 1 t
  rw [ht] at hw
  have h0 := widen_lift ev d _ _ _ hw
  have e0 : step (.widen ev d ⟨.done,1,[],[],t',u⟩)=.prefix u d (.ready ev t' []) := rfl
  have hP := RecipeTwoPrefixRecordsMachine.physical_prefix t' ht' [] e
  simp only [List.append_nil] at hP
  have h1 := prefix_lift u d _ _ _ hP
  have e1 : step (.prefix u d (.done t' p))=.reverse u t' p (RecipeDigitReverseMachine.start d) := rfl
  have h2 := reverse_lift u t' p _ _ _ (RecipeDigitReverseMachine.physical_source d)
  have e2 : step (.reverse u t' p ⟨.done,[],d.reverse⟩)=.suffix u (.ready [] t' d.reverse p) := rfl
  have hD : 0+d.reverse.length≤L := by simpa only [Nat.zero_add,List.length_reverse] using hd
  obtain ⟨k,hk,he⟩ := RecipeGreedySuffixRecordsMachine.physical_expand L R 0 t' ht' d.reverse hD p
  simp only [List.replicate_zero,Nat.zero_add,List.length_reverse] at he
  have h3 : Within (RecipeGreedySuffixRecordsMachine.price (w+1) 0 d.reverse)
      (.suffix u (.ready [] t' d.reverse p))
        (.suffix u (.done (List.replicate d.length ()) t'
          (TensorStreamGenerator.input w (RecipeGreedyTraceMachine.expand 0 d.reverse)++p))) :=
    ⟨k,hk,by rw [suffix_run,he]⟩
  have H := join (join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)) h3
  have hcost : CapWidthMachine.price 1 w+1+RecipeTwoPrefixRecordsMachine.price (w+1) e+1+
    (2*d.length+1)+1+RecipeGreedySuffixRecordsMachine.price (w+1) 0 d.reverse=price w e d := by
    unfold price; omega
  rw [hcost] at H
  simpa only [start,t',w,u,ev,p,RecipeRecordGroupMachine.source_input_append] using H

end Patience.Orders.Query.RecipeRecordStreamMachine
