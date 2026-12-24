module
public import Patience.OrdersRecipeFactorRecordWriter
public import Patience.OrdersRecipeLiteral36Machine

/-! # Physical fixed two and thirty-six records
No operand size is supplied. Read the actual width template and
emit the source constant via the checked literal machines, restore
that template, and write the canonical fixed-factor record with no
degree tokens. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeFixedRecordMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Payload := List TensorStreamGenerator.Symbol
abbrev Tag := FixedFactorMachine.Tag

def sourceFactor : Tag → Factor
  | .two => .two
  | .thirtySix => .thirtySix

inductive Config
  | two (tail : Payload) (c : SpanWordTransformMachine.Config)
  | thirtySix (tail : Payload) (c : RecipeLiteral36Machine.Config)
  | write (template : Word) (c : RecipeFactorRecordWriter.Config)
  | done (template : Word) (out : Payload)
deriving DecidableEq, Repr

abbrev Control := SpanWordTransformMachine.Phase ⊕
  (RecipeLiteral36Machine.Control ⊕ (RecipeFactorRecordWriter.Phase ⊕ Unit))

def control : Config → Control
  | .two _ c => .inl c.pc
  | .thirtySix _ c => .inr (.inl (RecipeLiteral36Machine.control c))
  | .write _ c => .inr (.inr (.inl c.pc))
  | .done _ _ => .inr (.inr (.inr ()))

def step : Config → Config
  | .two tail ⟨.done,t,[],[],x⟩ => .write t (RecipeFactorRecordWriter.start x [] (.fixed .two) tail)
  | .two tail c => .two tail (SpanWordTransformMachine.step c)
  | .thirtySix tail (.scan ⟨.done,t,[],[],x⟩) =>
    .write t (RecipeFactorRecordWriter.start x [] (.fixed .thirtySix) tail)
  | .thirtySix tail c => .thirtySix tail (RecipeLiteral36Machine.step c)
  | .write t ⟨.done,[],[],o⟩ => .done t o
  | .write t c => .write t (RecipeFactorRecordWriter.step c)
  | .done t o => .done t o

def start (tag : Tag) (t : Word) (tail : Payload) : Config :=
  match tag with
  | .two => .two tail (SpanWordTransformMachine.start (.literal 2) t)
  | .thirtySix => .thirtySix tail (.take t)

def result : Config → Option (Word × Payload)
  | .done t o => some (t,o)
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

theorem two_lift (tail : Payload) (k : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run k q=z) : Within k (.two tail q) (.two tail z) := by
  let stop : SpanWordTransformMachine.Config → Prop := fun c => ∃ t a, c=⟨.done,t,[],[],a⟩
  refine lift (.two tail) SpanWordTransformMachine.run SpanWordTransformMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,a,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,tmp,rev,a⟩
    cases pc <;> try rfl
    cases tmp <;> cases rev <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem thirtySix_lift (tail : Payload) (k : ℕ) (q z : RecipeLiteral36Machine.Config)
    (h : RecipeLiteral36Machine.run k q=z) : Within k (.thirtySix tail q) (.thirtySix tail z) := by
  let stop : RecipeLiteral36Machine.Config → Prop := fun c => ∃ t d, c=.scan ⟨.done,t,[],[],d⟩
  refine lift (.thirtySix tail) RecipeLiteral36Machine.run RecipeLiteral36Machine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,d,rfl⟩
    rfl
  · intro c hc
    cases c with
    | scan p =>
      rcases p with ⟨pc,t,s,v,d⟩
      cases pc <;> try rfl
      cases s <;> cases v <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)
    | _ => rfl

theorem write_lift (t : Word) (k : ℕ) (q z : RecipeFactorRecordWriter.Config)
    (h : RecipeFactorRecordWriter.run k q=z) : Within k (.write t q) (.write t z) := by
  refine lift (.write t) RecipeFactorRecordWriter.run RecipeFactorRecordWriter.step
    (fun c => ∃ x, c=⟨.done,[],[],x⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨x,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,x,d,o⟩
    cases pc <;> try rfl
    cases x <;> cases d <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

def price (s : ℕ) := 9*s+10

theorem physical_fixed_record (tag : Tag) {w : ℕ} (t : Word) (ht : t.length=w+1) (tail : Payload) :
    Within (price (w+1)) (start tag t tail)
      (.done t (TensorStreamGenerator.inputRecord w (sourceFactor tag)++tail)) := by
  let f := sourceFactor tag
  let out := TensorStreamGenerator.inputRecord w f++tail
  let x := bits (w+1) (size f)
  have H0 : Within (7*(w+1)+4) (start tag t tail)
      (.write t (RecipeFactorRecordWriter.start x [] (.fixed tag) tail)) := by
    cases tag with
    | two =>
      have h := SpanWordTransformMachine.literal_input 2 t
      rw [ht] at h
      have he : step (.two tail ⟨.done,t,[],[],bits (w+1) 2⟩)=
          .write t (RecipeFactorRecordWriter.start (bits (w+1) 2) [] (.fixed .two) tail) := rfl
      have hh := join (two_lift tail _ _ _ h) (one he)
      simpa only [SpanWordTransformMachine.price,start,x,f,sourceFactor,size,show 7*(w+1)+3+1=7*(w+1)+4 by omega] using hh
    | thirtySix =>
      have h : RecipeLiteral36Machine.run (RecipeLiteral36Machine.price (w+1)) (.take t)=
          .scan ⟨.done,t,[],[],bits (w+1) 36⟩ := by
        cases t with
        | nil => simp at ht
        | cons b bs => simpa only [←ht,List.length_cons] using RecipeLiteral36Machine.physical_nonempty b bs
      have he : step (.thirtySix tail (.scan ⟨.done,t,[],[],bits (w+1) 36⟩))=
          .write t (RecipeFactorRecordWriter.start (bits (w+1) 36) [] (.fixed .thirtySix) tail) := rfl
      have hh := join (thirtySix_lift tail _ _ _ h) (one he)
      simpa only [RecipeLiteral36Machine.price,start,x,f,sourceFactor,size,show 7*(w+1)+3+1=7*(w+1)+4 by omega] using hh
  have h1 := RecipeFactorRecordWriter.physical_inputRecord w f tail
  have htag : FactorDispatchMachine.tag f=.fixed tag := by cases tag <;> rfl
  have hd : FactorDispatchMachine.degree f=[] := by cases tag <;> rfl
  rw [htag,hd] at h1
  have H1 := write_lift t _ _ _ h1
  have e : step (.write t ⟨.done,[],[],out⟩)=.done t out := rfl
  have hprice : 7*(w+1)+4+RecipeFactorRecordWriter.price (w+1) 0+1=price (w+1) := by
    unfold RecipeFactorRecordWriter.price price
    simp only [Nat.add_zero]
    omega
  have H := join (join H0 H1) (one e)
  simpa only [List.length_nil,hprice,out,f] using H

end Patience.Orders.Query.RecipeFixedRecordMachine
