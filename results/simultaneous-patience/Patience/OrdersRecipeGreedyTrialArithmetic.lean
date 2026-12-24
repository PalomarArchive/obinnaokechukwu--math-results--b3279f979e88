module
public import Patience.OrdersRecipeReserveUnwind
public import Patience.OrdersRecipeTestStockMachine

/-! # Actual arithmetic trial for stored greedy operands
Compute the original two products in order, then its cap comparison.
Reuse the same verified physical multiplication and comparison
controllers from their stored input states. Restore cap, prefixWord
and suffix reserve; physically clear the other trial banks. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyTrialArithmetic

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Product := RecipeReserveUnwind.Config
abbrev Comparison := RecipeTestStockMachine.Config

def productStart (a b : Word) : Product := .wire b [] (SqrtSquareWireMachine.start a)

theorem physical_product_ready {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) (h : a*b<2^w) :
    RecipeReserveUnwind.Within (20*w^2+22*w+7)
      (productStart (bits w a) (bits w b)) (.done (bits w a) (bits w b) (bits w (a*b)) []) := by
  let x := bits w a
  let y := bits w b
  have hw := SqrtSquareWireMachine.physical_square_wires x
  simp only [x,bits_length] at hw
  have h0 := RecipeReserveUnwind.wire_lift y [] _ _ _ hw
  have e0 : RecipeReserveUnwind.step (.wire y [] ⟨.done,x,[],x.reverse⟩)=
    .mul x [] (MultiplicationMachine.start x.reverse y) := rfl
  have h1 := RecipeReserveUnwind.mul_lift x [] _ _ _ (MultiplicationMachine.mulW_input_value w a b ha hb h)
  have e1 : RecipeReserveUnwind.step (.mul x []
      ⟨.done,[],y,bits w (a*b),[],[],MultiplicationMachine.cleanInner⟩)=
    .done x y (bits w (a*b)) [] := rfl
  have h2 := RecipeReserveUnwind.join
    (RecipeReserveUnwind.join (RecipeReserveUnwind.join h0 (RecipeReserveUnwind.one e0)) h1)
    (RecipeReserveUnwind.one e1)
  simpa only [productStart,x,y,SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price,
    show 5*w+2+1+(20*w^2+17*w+3)+1=20*w^2+22*w+7 by omega] using h2

def comparisonStart (r a : Word) : Comparison := .packet ⟨[],[]⟩ (SpanPacketMachine.start false r a)

theorem physical_comparison_ready {w R a : ℕ} (hR : R<2^w) (ha : a<2^w) :
    RecipeTestStockMachine.Within (23*w+11)
      (comparisonStart (bits w R) (bits w a)) (.done ⟨[],[]⟩ (bits w R) (decide (a≤R))) := by
  let x := bits w R
  let y := bits w a
  let b := decide (a≤R)
  let s := bits w (if R<a then R else R-a)
  let p : RecipeReserveMachine.Kept := ⟨[],[]⟩
  let packet := ConditionalMachine.interleave x y
  have hp := SpanPacketMachine.packet_input false x y (by simp only [x,y,bits_length])
  simp only [x,bits_length,Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at hp
  have h0 := RecipeTestStockMachine.packet_lift p _ _ _ hp
  have e0 : RecipeTestStockMachine.step (.packet p ⟨.done,false,x,y,[],[],[],packet⟩)=
    .compare p x y (ConditionalMachine.start packet) := rfl
  have h1 := RecipeTestStockMachine.compare_lift p x y _ _ _ (ConditionalMachine.io_correct w R a hR ha).2
  have e1 : RecipeTestStockMachine.step (.compare p x y ⟨.done,[],[],[],b::s⟩)=.clear p x y s b := rfl
  have h2 := RecipeTestStockMachine.physical_clear p x y s b
  simp only [y,s,bits_length] at h2
  have h3 : RecipeTestStockMachine.Within (w+w+1) _ _ := ⟨_,le_rfl,h2⟩
  have hh := RecipeTestStockMachine.join (RecipeTestStockMachine.join (RecipeTestStockMachine.join
    (RecipeTestStockMachine.join h0 (RecipeTestStockMachine.one e0)) h1) (RecipeTestStockMachine.one e1)) h3
  simpa only [comparisonStart,x,y,b,p,SpanPacketMachine.price,Bool.false_eq_true,ite_false,
    show 14*w+5+1+(7*w+3)+1+(w+w+1)=23*w+11 by omega] using hh

inductive Config
  | first (cap reserve : Word) (c : Product)
  | second (cap prefixWord exchange : Word) (c : Product)
  | compare (prefixWord exchange product reserve : Word) (c : Comparison)
  | clear (cap prefixWord reserve exchange product : Word) (fits : Bool)
  | done (cap prefixWord reserve : Word) (fits : Bool)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveUnwind.Control ⊕ (RecipeReserveUnwind.Control ⊕
  (RecipeTestStockMachine.Control ⊕ (Bool ⊕ Bool)))

def control : Config → Control
  | .first _ _ c => .inl (RecipeReserveUnwind.control c)
  | .second _ _ _ c => .inr (.inl (RecipeReserveUnwind.control c))
  | .compare _ _ _ _ c => .inr (.inr (.inl (RecipeTestStockMachine.control c)))
  | .clear _ _ _ _ _ b => .inr (.inr (.inr (.inl b)))
  | .done _ _ _ b => .inr (.inr (.inr (.inr b)))

def step : Config → Config
  | .first r z (.done c e x []) => .second r c e (productStart x z)
  | .first r z q => .first r z (RecipeReserveUnwind.step q)
  | .second r c e (.done x z y []) => .compare c e x z (comparisonStart r y)
  | .second r c e q => .second r c e (RecipeReserveUnwind.step q)
  | .compare c e x z (.done ⟨[],[]⟩ r b) => .clear r c z e x b
  | .compare c e x z q => .compare c e x z (RecipeTestStockMachine.step q)
  | .clear r c z (_::e) x b => .clear r c z e x b
  | .clear r c z [] (_::x) b => .clear r c z [] x b
  | .clear r c z [] [] b => .done r c z b
  | .done r c z b => .done r c z b

def start (r c e z : Word) : Config := .first r z (productStart c e)

def result : Config → Option Bool
  | .done _ _ _ b => some b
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

theorem product_lift (f : Product → Config) (h : ∀ c, (∀ a b out, c≠.done a b out []) →
    step (f c)=f (RecipeReserveUnwind.step c))
    (k : ℕ) (q z : Product) (he : RecipeReserveUnwind.Within k q z) : Within k (f q) (f z) := by
  obtain ⟨i,hi,he⟩ := he
  obtain ⟨l,hl,eq⟩ := lift f RecipeReserveUnwind.run RecipeReserveUnwind.step
    (fun c => ∃ a b x, c=.done a b x []) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,x,rfl⟩; rfl)
    (fun c hc => h c (fun a b x he => hc ⟨a,b,x,he⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem compare_lift (c e x z : Word) (k : ℕ) (a q : Comparison)
    (h : RecipeTestStockMachine.Within k a q) : Within k (.compare c e x z a) (.compare c e x z q) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.compare c e x z) RecipeTestStockMachine.run RecipeTestStockMachine.step
    (fun c => ∃ r b, c=.done ⟨[],[]⟩ r b) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,b,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | done p r b =>
        rcases p with ⟨n,t⟩
        cases n <;> cases t <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)
      | _ => rfl) i a q he
  exact ⟨l,hl.trans hi,eq⟩

theorem physical_clear (r c z e x : Word) (b : Bool) :
    run (e.length+x.length+1) (.clear r c z e x b)=.done r c z b := by
  induction e with
  | cons u e ih =>
    rw [List.length_cons,show e.length+1+x.length+1=(e.length+x.length+1)+1 by omega]
    exact ih
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    induction x with
    | nil => rfl
    | cons u x ih => exact ih

def price (w : ℕ) := 40*w^2+69*w+29

theorem physical_trial_arithmetic {w R c e z : ℕ} (hR : R<2^w) (hc : 0<c) (he : 0<e) (hz : 0<z)
    (h : c*e*z<2^w) :
    Within (price w) (start (bits w R) (bits w c) (bits w e) (bits w z))
      (.done (bits w R) (bits w c) (bits w z) (decide (c*e*z≤R))) := by
  let r := bits w R
  let cv := bits w c
  let ev := bits w e
  let zv := bits w z
  let x := bits w (c*e)
  let y := bits w (c*e*z)
  let b := decide (c*e*z≤R)
  have hce := (Nat.le_mul_of_pos_right (c*e) hz).trans_lt h
  have hc' := (Nat.le_mul_of_pos_right c he).trans_lt hce
  have he' := (Nat.le_mul_of_pos_left e hc).trans_lt hce
  have hz' := (Nat.le_mul_of_pos_left z (Nat.mul_pos hc he)).trans_lt h
  have hf (q : Product) (hq : ∀ a b x, q≠.done a b x []) :
      step (.first r zv q)=.first r zv (RecipeReserveUnwind.step q) := by
    cases q with
    | done a b out t => cases t <;> first | rfl | exact False.elim (hq _ _ _ rfl)
    | _ => rfl
  have hs (q : Product) (hq : ∀ a b x, q≠.done a b x []) :
      step (.second r cv ev q)=.second r cv ev (RecipeReserveUnwind.step q) := by
    cases q with
    | done a b out t => cases t <;> first | rfl | exact False.elim (hq _ _ _ rfl)
    | _ => rfl
  have h0 := product_lift (.first r zv) hf _ _ _ (physical_product_ready hc' he' hce)
  have e0 : step (.first r zv (.done cv ev x []))=.second r cv ev (productStart x zv) := rfl
  have h1 := product_lift (.second r cv ev) hs _ _ _ (physical_product_ready hce hz' h)
  have e1 : step (.second r cv ev (.done x zv y []))=.compare cv ev x zv (comparisonStart r y) := rfl
  have h2 := compare_lift cv ev x zv _ _ _ (physical_comparison_ready hR h)
  have e2 : step (.compare cv ev x zv (.done ⟨[],[]⟩ r b))=.clear r cv zv ev x b := rfl
  have hc0 := physical_clear r cv zv ev x b
  simp only [ev,x,bits_length] at hc0
  have h3 : Within (w+w+1) _ _ := ⟨_,le_rfl,hc0⟩
  have hh := join (join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)) h3
  simpa only [price,start,r,cv,ev,zv,b,
    show (20*w^2+22*w+7)+1+(20*w^2+22*w+7)+1+(23*w+11)+1+(w+w+1)=40*w^2+69*w+29 by omega] using hh

end Patience.Orders.Query.RecipeGreedyTrialArithmetic
