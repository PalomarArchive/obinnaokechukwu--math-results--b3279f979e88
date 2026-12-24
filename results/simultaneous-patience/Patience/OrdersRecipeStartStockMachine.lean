module
public import Patience.OrdersRecipeStartStockLog
public import Patience.OrdersRecipeUnaryDecodeMachine

/-! # Actual dyadic completion of startStock
Transfer the real logarithm count to the binary decoder. Physically
make a second unary count for the consuming exponentiation loop,
emit width-matched 2, and run source schoolbook power. Retain the
original unary count for the eventual leading factor stream. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStartStockMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Held where
  prior : RecipeStartStockLog.Past
  log : RecipeLogMachine.Frame
  dividend : Word
deriving DecidableEq, Repr

structure AfterCopy where
  held : Held
  binaryCount : Word
  count : Tape
  unit : Tape
deriving DecidableEq, Repr

inductive Config
  | log (c : RecipeStartStockLog.Config)
  | decode (f : Held) (spare : Word) (c : RecipeBinaryToUnaryMachine.Config)
  | copy (f : Held) (spare binary : Word) (c : RecipeWorkspaceTapeMachine.Config)
  | trim (left : Fin 6) (f : AfterCopy) (spare : Word) (exponent : Tape)
  | literal (f : AfterCopy) (exponent : Tape) (c : SpanWordTransformMachine.Config)
  | power (f : AfterCopy) (spare : Word) (c : RecipePowerMachine.Config)
deriving DecidableEq, Repr

abbrev Control := RecipeStartStockLog.Control ⊕ (RecipeBinaryToUnaryMachine.Control ⊕
  (RecipeWorkspaceTapeMachine.Phase ⊕ (Fin 6 ⊕ (SpanWordTransformMachine.Phase ⊕ RecipePowerMachine.Control))))

def control : Config → Control
  | .log c => .inl (RecipeStartStockLog.control c)
  | .decode _ _ c => .inr (.inl (RecipeBinaryToUnaryMachine.control c))
  | .copy _ _ _ c => .inr (.inr (.inl c.pc))
  | .trim i _ _ _ => .inr (.inr (.inr (.inl i)))
  | .literal _ _ c => .inr (.inr (.inr (.inr (.inl c.pc))))
  | .power _ _ c => .inr (.inr (.inr (.inr (.inr (RecipePowerMachine.control c)))))

def step : Config → Config
  | .log (.log p z (.done f r)) =>
      .decode ⟨p,{f with count := []},r⟩ z (RecipeBinaryToUnaryMachine.start f.count)
  | .log c => .log (RecipeStartStockLog.step c)
  | .decode f z (.decode b ⟨.done,[],u,[]⟩) =>
      .copy f z b (RecipeWorkspaceTapeMachine.start u [()])
  | .decode f z c => .decode f z (RecipeBinaryToUnaryMachine.step c)
  | .copy f z b ⟨.done,u,t,[],[],n⟩ => .trim 5 ⟨f,b,u,t⟩ z n
  | .copy f z b c => .copy f z b (RecipeWorkspaceTapeMachine.step c)
  | .trim i f z n =>
    if h : i.val=0 then .literal f n (SpanWordTransformMachine.start (.literal 2) z)
    else match n with
      | [] => .trim i f z []
      | ()::ns => .trim ⟨i.val-1,by omega⟩ f z ns
  | .literal f n ⟨.done,z,[],[],b⟩ => .power f z (RecipePowerMachine.start n b)
  | .literal f n c => .literal f n (SpanWordTransformMachine.step c)
  | .power f z c => .power f z (RecipePowerMachine.step c)

def start (n : Tape) (t x : Word) : Config := .log (RecipeStartStockLog.start n t x)

def result : Config → Option (Word × Word × Tape)
  | .power f _ (.done _ q) => some (f.binaryCount,q,f.count)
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

theorem log_lift (k : ℕ) (q z : RecipeStartStockLog.Config) (h : RecipeStartStockLog.Within k q z) :
    Within k (.log q) (.log z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift Config.log RecipeStartStockLog.run RecipeStartStockLog.step
    (fun c => ∃ p a f x, c=.log p a (.done f x)) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,a,f,x,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | log p a c => cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem decode_lift (f : Held) (a : Word) (k : ℕ) (q z : RecipeBinaryToUnaryMachine.Config)
    (h : RecipeBinaryToUnaryMachine.Within k q z) : Within k (.decode f a q) (.decode f a z) := by
  obtain ⟨i,hi,he⟩ := h
  let stop : RecipeBinaryToUnaryMachine.Config → Prop := fun c => ∃ b n, c=.decode b ⟨.done,[],n,[]⟩
  obtain ⟨l,hl,eq⟩ := lift (.decode f a) RecipeBinaryToUnaryMachine.run RecipeBinaryToUnaryMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨b,n,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | wire q => rfl
      | decode b q =>
        rcases q with ⟨pc,i,n,r⟩
        cases pc <;> try rfl
        cases i <;> cases r <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem copy_lift (f : Held) (b a : Word) (k : ℕ) (q z : RecipeWorkspaceTapeMachine.Config)
    (h : RecipeWorkspaceTapeMachine.run k q=z) : Within k (.copy f b a q) (.copy f b a z) := by
  refine lift (.copy f b a) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step
    (fun c => ∃ l r w, c=⟨.done,l,r,[],[],w⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨l,r,w,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,l,r,a,b,w⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem literal_lift (f : AfterCopy) (e : Tape) (k : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run k q=z) : Within k (.literal f e q) (.literal f e z) := by
  refine lift (.literal f e) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ x a, c=⟨.done,x,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨x,a,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v,a⟩
    cases pc <;> try rfl
    cases s <;> cases v <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem power_run (f : AfterCopy) (z : Word) (k : ℕ) (c : RecipePowerMachine.Config) :
    run k (.power f z c)=.power f z (RecipePowerMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w n e : ℕ) := RecipeStartStockLog.price w n+RecipeBinaryToUnaryMachine.price w e+
  RecipeWorkspaceTapeMachine.price e 1+SpanWordTransformMachine.price w+RecipePowerMachine.price w e+10

theorem physical_init_frame {w : ℕ} (t : Word) (ht : t.length=w) (R n : ℕ)
    (h2 : 2<2^w) (hx : R<2^w) (hs : stock n<2^w) :
    let e := Nat.log 2 (R/stock n)
    ∃ k≤price w n e, ∃ f,
      run k (start (List.replicate n ()) t (bits w R))=.power f (bits w 0) (.done (bits w 2) (bits w (2^e))) ∧
      f.binaryCount=bits w e ∧ f.count=List.replicate e () ∧
      f.held.prior.prior.held=⟨List.replicate n (),t⟩ ∧ f.held.prior.prior.cap=bits w R := by
  let Q := R/stock n
  let e := Nat.log 2 Q
  let q := bits w e
  let es := List.replicate e ()
  let z := bits w 0
  let p : RecipeStartStockLog.Past :=
    ⟨⟨⟨List.replicate n (),t⟩,bits w R,bits (w+1) (R%stock n)⟩,bits (w+1) (stock n)⟩
  have hq : Q<2^w := (Nat.div_le_self R (stock n)).trans_lt hx
  have he : e<2^w := (Nat.log_le_self 2 Q).trans_lt hq
  have hh : 2^e<2^w := by
    by_cases hz : Q=0
    · have hh : e=0 := by unfold e; simp [hz]
      simpa only [hh,pow_zero] using (show 1<2^w by omega)
    · exact (Nat.pow_log_le_self 2 hz).trans_lt hq
  obtain ⟨u,r,h0⟩ := RecipeStartStockLog.physical_log t ht R n h2 hx hs
  let f := RecipeLogMachine.frame w 2 e u
  let g : Held := ⟨p,{f with count := []},r⟩
  let f' : AfterCopy := ⟨g,q,es,[()]⟩
  have H0 := log_lift _ _ _ h0
  have e0 : step (.log (.log p z (.done f r)))=.decode g z (RecipeBinaryToUnaryMachine.start q) := rfl
  have H1 := decode_lift g z _ _ _ (RecipeBinaryToUnaryMachine.physical_binary_to_unary he)
  have e1 : step (.decode g z (.decode q ⟨.done,[],es,[]⟩))=.copy g z q (RecipeWorkspaceTapeMachine.start es [()]) := rfl
  have H2 := copy_lift g z q _ _ _ (RecipeWorkspaceTapeMachine.input e 1)
  rw [Nat.mul_one] at H2
  have e2 : run 7 (.copy g z q ⟨.done,es,[()],[],[],List.replicate (e+5) ()⟩)=
    .literal f' es (SpanWordTransformMachine.start (.literal 2) z) := rfl
  have hL := SpanWordTransformMachine.literal_input 2 z
  simp only [z,bits_length] at hL
  have H3 := literal_lift f' es _ _ _ hL
  have e3 : step (.literal f' es ⟨.done,z,[],[],bits w 2⟩)=
    .power f' z (RecipePowerMachine.start es (bits w 2)) := rfl
  have hp := RecipePowerMachine.physical_powW (n := e) h2 (by decide : 0<2) hh
  rw [powW_spec w 2 e (by decide) h2 hh] at hp
  obtain ⟨k,hk,hr⟩ := hp
  have H4 : Within (RecipePowerMachine.price w e) (.power f' z (RecipePowerMachine.start es (bits w 2)))
      (.power f' z (.done (bits w 2) (bits w (2^e)))) := ⟨k,hk,by rw [power_run,hr]⟩
  have H := join (join (join (join (join (join (join (join H0 (one e0)) H1) (one e1)) H2)
    (show Within 7 _ _ from ⟨7,le_rfl,e2⟩)) H3) (one e3)) H4
  obtain ⟨i,hi,hi'⟩ := H
  refine ⟨i,?_,f',hi',rfl,rfl,rfl,rfl⟩
  unfold price
  change i≤RecipeStartStockLog.price w n+RecipeBinaryToUnaryMachine.price w e+
    RecipeWorkspaceTapeMachine.price e 1+SpanWordTransformMachine.price w+RecipePowerMachine.price w e+10
  omega

theorem physical_init {w : ℕ} (t : Word) (ht : t.length=w) (R n : ℕ)
    (h2 : 2<2^w) (hx : R<2^w) (hs : stock n<2^w) :
    let e := Nat.log 2 (R/stock n)
    ∃ k≤price w n e, result (run k (start (List.replicate n ()) t (bits w R)))=
      some (bits w e,bits w (2^e),List.replicate e ()) := by
  obtain ⟨k,hk,f,he,hd,hr⟩ := physical_init_frame t ht R n h2 hx hs
  exact ⟨k,hk,by rw [he]; simp only [result,hd,hr.1]⟩

theorem physical_source_init (L R n : ℕ) (hR : 0<R) (hn : n≤L) (hf : stock n≤R)
    (t : Word) (ht : t.length=W L R) :
    let w := W L R
    let e := (startStock L R n).1.1
    ∃ k≤price w n e,
      result (run k (start (List.replicate n ()) t (bits w R)))=
        some (bits w e,bits w (startStock L R n).1.2,List.replicate e ()) := by
  let w := W L R
  have h2 : 2<2^w := (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold w W; omega))
  obtain ⟨k,hk,he⟩ := physical_init t ht R n h2 (capWidth L R) (hf.trans_lt (capWidth L R))
  have h := (initialize_spec L R n hR hn hf).1
  exact ⟨k,by rw [h]; exact hk,by rw [h]; exact he⟩

end Patience.Orders.Query.RecipeStartStockMachine
