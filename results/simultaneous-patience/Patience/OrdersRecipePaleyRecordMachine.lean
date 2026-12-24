module
public import Patience.OrdersRecipePaleySizeDegree
public import Patience.OrdersRecipeFactorRecordWriter
public import Patience.OrdersRecipeStockWordDrain

/-! # Actual source Paley generator-input record from unary level
Compute the source factor size with checked physical arithmetic and
produce a distinct physical degree tape. Emit that actual factor
record and physically retire the residual arithmetic words and
round tokens. Original level and template are available for reuse. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePaleyRecordMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Payload := List TensorStreamGenerator.Symbol

structure Kept where
  template : Word
  three : Word
  power : Word
  one : Word

structure Ready where
  prior : Kept
  level : Tape
  rounds : Tape

inductive Config
  | size (tail : Payload) (c : RecipePaleySizeDegree.Config)
  | degree (p : Kept) (size : Word) (tail : Payload) (c : RecipeWorkspaceTapeMachine.Config)
  | trim (left : Fin 5) (p : Ready) (size : Word) (tail : Payload) (degree : Tape)
  | write (p : Ready) (c : RecipeFactorRecordWriter.Config)
  | drain (j : Tape) (t : Word) (u : Tape) (out : Payload) (c : RecipeStockWordDrain.Config 3)
  | rounds (j : Tape) (t : Word) (u : Tape) (out : Payload)
  | done (j : Tape) (t : Word) (out : Payload)

abbrev Control := RecipePaleySizeDegree.Control ⊕ (RecipeWorkspaceTapeMachine.Phase ⊕
  (Fin 5 ⊕ (RecipeFactorRecordWriter.Phase ⊕ (Fin 4 ⊕ Bool))))

def control : Config → Control
  | .size _ c => .inl (RecipePaleySizeDegree.control c)
  | .degree _ _ _ c => .inr (.inl c.pc)
  | .trim i _ _ _ _ => .inr (.inr (.inl i))
  | .write _ c => .inr (.inr (.inr (.inl c.pc)))
  | .drain _ _ _ _ c => .inr (.inr (.inr (.inr (.inl c.pc))))
  | .rounds _ _ _ _ => .inr (.inr (.inr (.inr (.inr false))))
  | .done _ _ _ => .inr (.inr (.inr (.inr (.inr true))))

def step : Config → Config
  | .size tail (.done p b ⟨x,y,[],[],a⟩) =>
    .degree ⟨p.template,b,x,y⟩ a tail (RecipeWorkspaceTapeMachine.start p.level p.rounds)
  | .size tail c => .size tail (RecipePaleySizeDegree.step c)
  | .degree p a tail ⟨.done,j,u,[],[],d⟩ => .trim 4 ⟨p,j,u⟩ a tail d
  | .degree p a tail c => .degree p a tail (RecipeWorkspaceTapeMachine.step c)
  | .trim i p a tail d =>
    if h : i.val=0 then .write p (RecipeFactorRecordWriter.start a d .paley tail)
    else match d with
      | [] => .trim i p a tail []
      | ()::u => .trim ⟨i.val-1,by omega⟩ p a tail u
  | .write p ⟨.done,[],[],out⟩ =>
    .drain p.level p.prior.template p.rounds out
      (RecipeStockWordDrain.start ![p.prior.three,p.prior.power,p.prior.one])
  | .write p c => .write p (RecipeFactorRecordWriter.step c)
  | .drain j t u out c =>
    if c.pc.val=3 then .rounds j t u out
    else .drain j t u out (RecipeStockWordDrain.step c)
  | .rounds j t (()::u) out => .rounds j t u out
  | .rounds j t [] out => .done j t out
  | .done j t out => .done j t out

def start (j : Tape) (t : Word) (tail : Payload) : Config := .size tail (RecipePaleySizeDegree.start j t)

def result : Config → Option Payload
  | .done _ _ x => some x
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

theorem size_lift (tail : Payload) (k : ℕ) (a q : RecipePaleySizeDegree.Config)
    (h : RecipePaleySizeDegree.run k a=q) : Within k (.size tail a) (.size tail q) := by
  refine lift (.size tail) RecipePaleySizeDegree.run RecipePaleySizeDegree.step
    (fun q => ∃ p x r, q=.done p x r) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k a q h
  · rintro q ⟨p,x,r,rfl⟩
    rfl
  · intro q hq
    cases q <;> first | rfl | exact False.elim (hq ⟨_,_,_,rfl⟩)

theorem degree_lift (p : Kept) (a : Word) (tail : Payload) (k : ℕ) (x z : RecipeWorkspaceTapeMachine.Config)
    (h : RecipeWorkspaceTapeMachine.run k x=z) : Within k (.degree p a tail x) (.degree p a tail z) := by
  refine lift (.degree p a tail) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step
    (fun c => ∃ j u d, c=⟨.done,j,u,[],[],d⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k x z h
  · rintro c ⟨j,u,d,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,j,u,x,y,d⟩
    cases pc <;> try rfl
    cases x <;> cases y <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem write_lift (p : Ready) (k : ℕ) (q z : RecipeFactorRecordWriter.Config)
    (h : RecipeFactorRecordWriter.run k q=z) : Within k (.write p q) (.write p z) := by
  refine lift (.write p) RecipeFactorRecordWriter.run RecipeFactorRecordWriter.step
    (fun c => ∃ x, c=⟨.done,[],[],x⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨x,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,x,d,o⟩
    cases pc <;> try rfl
    cases x <;> cases d <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem drain_lift (j : Tape) (t : Word) (u : Tape) (out : Payload) (k : ℕ) (q z : RecipeStockWordDrain.Config 3)
    (h : RecipeStockWordDrain.run k q=z) : Within k (.drain j t u out q) (.drain j t u out z) := by
  refine lift (.drain j t u out) RecipeStockWordDrain.run RecipeStockWordDrain.step
    (fun c => c.pc.val=3) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · intro c hc
    have hh : ¬c.pc.val<3 := by omega
    simp only [RecipeStockWordDrain.step,hh,↓reduceDIte]
  · intro c hc
    simp only [step,hc,ite_false]

def price (s j : ℕ) := RecipePaleySizeDegree.price s j+RecipeWorkspaceTapeMachine.price j 2+
  RecipeFactorRecordWriter.price s (2*j+1)+3*(s+1)+12

set_option maxHeartbeats 650000 in
theorem physical_paley_record {w j : ℕ} (t : Word) (ht : t.length=w+1) (tail : Payload)
    (h : size (.paley j)<2^(w+1)) :
    Within (price (w+1) j) (start (List.replicate j ()) t tail)
      (.done (List.replicate j ()) t (TensorStreamGenerator.inputRecord w (.paley j)++tail)) := by
  let s := w+1
  let e := 2*j+1
  let a := bits s (size (.paley j))
  let b := bits s (3^e)
  let jv := List.replicate j ()
  let u := List.replicate 2 ()
  let deg := List.replicate e ()
  let p : Kept := ⟨t,bits s 3,b,bits s 1⟩
  let f : Ready := ⟨p,jv,u⟩
  let out := TensorStreamGenerator.inputRecord w (.paley j)++tail
  let banks : RecipeStockWordDrain.Banks 3 := ![bits s 3,b,bits s 1]
  obtain ⟨k,hk,he⟩ := RecipePaleySizeDegree.physical_size t ht h
  obtain ⟨i,hi,eq⟩ := size_lift tail k _ _ he
  have H0 : Within (RecipePaleySizeDegree.price s j) (start jv t tail)
      (.size tail (.done ⟨jv,u,t⟩ (bits s 3) ⟨b,bits s 1,[],[],a⟩)) := ⟨i,hi.trans hk,eq⟩
  have e0 : step (.size tail (.done ⟨jv,u,t⟩ (bits s 3) ⟨b,bits s 1,[],[],a⟩))=
    .degree p a tail (RecipeWorkspaceTapeMachine.start jv u) := rfl
  have H1 := degree_lift p a tail _ _ _ (RecipeWorkspaceTapeMachine.input j 2)
  have e1 : run 6 (.degree p a tail ⟨.done,jv,u,[],[],List.replicate (j*2+5) ()⟩)=
    .write f (RecipeFactorRecordWriter.start a deg .paley tail) := by
    rw [show j*2+5=e+1+1+1+1 by unfold e; omega]; rfl
  have hW : RecipeFactorRecordWriter.run (RecipeFactorRecordWriter.price s e)
    (RecipeFactorRecordWriter.start a deg .paley tail)=⟨.done,[],[],out⟩ := by
    simpa only [FactorDispatchMachine.degree,List.length_replicate,FactorDispatchMachine.tag,s,e,a,deg,out]
      using RecipeFactorRecordWriter.physical_inputRecord w (.paley j) tail
  have H2 : Within (RecipeFactorRecordWriter.price s e)
      (.write f (RecipeFactorRecordWriter.start a deg .paley tail)) (.write f ⟨.done,[],[],out⟩) :=
    write_lift f _ _ _ hW
  have e2 : step (.write f ⟨.done,[],[],out⟩)=
    .drain jv t u out (RecipeStockWordDrain.start banks) := rfl
  have hbnd (i : Fin 3) : (banks i).length≤s := by fin_cases i <;> simp [banks,b,bits_length]
  obtain ⟨k',hk',he'⟩ := RecipeStockWordDrain.physical_drain s banks hbnd
  obtain ⟨i',hi',eq'⟩ := drain_lift jv t u out k' _ _ he'
  have H3 : Within (3*(s+1)) (.drain jv t u out (RecipeStockWordDrain.start banks))
      (.drain jv t u out ⟨3,fun _ => []⟩) := ⟨i',hi'.trans hk',eq'⟩
  have e3 : run 4 (.drain jv t u out ⟨3,fun _ => []⟩)=.done jv t out := rfl
  have H := join (join (join (join (join (join H0 (one e0)) H1)
    (show Within 6 _ _ from ⟨6,le_rfl,e1⟩)) H2) (one e2)) H3
  have H4 := join H (show Within 4 _ _ from ⟨4,le_rfl,e3⟩)
  change Within (RecipePaleySizeDegree.price s j+1+RecipeWorkspaceTapeMachine.price j 2+6+
    RecipeFactorRecordWriter.price s e+1+3*(s+1)+4) _ _ at H4
  have hcost : RecipePaleySizeDegree.price s j+1+RecipeWorkspaceTapeMachine.price j 2+6+
    RecipeFactorRecordWriter.price s e+1+3*(s+1)+4=price s j := by unfold price; change _=RecipePaleySizeDegree.price s j+RecipeWorkspaceTapeMachine.price j 2+RecipeFactorRecordWriter.price s e+3*(s+1)+12; omega
  rw [hcost] at H4
  exact H4

end Patience.Orders.Query.RecipePaleyRecordMachine
