module
public import Patience.OrdersRecipeReserveDescentReset
public import Patience.OrdersRecipeReserveUnwindReset

/-! # Complete finite physical execution of the literal source reserve
Read one supplied physical unary node token, generate/store the exact
left operand, and increment the real level tape. Return through the
physical LIFO operand stack after emitting the source identity, using
the already verified drain-clean recurrence. No left-fold replacement. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Stack := RecipeReserveReturnStack.Stack

structure Kept where
  level : Tape
  template : Word
deriving DecidableEq, Repr

inductive Config
  | ready (p : Kept) (remaining depth : Tape) (s : Stack)
  | descend (remaining depth : Tape) (c : RecipeReserveDescentReset.Config)
  | bumpDepth (p : Kept) (remaining depth : Tape) (s : Stack)
  | identity (level depth : Tape) (s : Stack) (c : SpanWordTransformMachine.Config)
  | back (p : Kept) (depth : Tape) (a : Word) (s : Stack)
  | unwind (p : Kept) (depth : Tape) (c : RecipeReserveUnwindReset.Config)
  | done (p : Kept) (a : Word) (s : Stack)
deriving DecidableEq, Repr

abbrev Control := Fin 4 ⊕ (RecipeReserveDescentReset.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ RecipeReserveUnwindReset.Control))

def control : Config → Control
  | .ready _ _ _ _ => .inl 0
  | .back _ _ _ _ => .inl 1
  | .done _ _ _ => .inl 2
  | .bumpDepth _ _ _ _ => .inl 3
  | .descend _ _ c => .inr (.inl (RecipeReserveDescentReset.control c))
  | .identity _ _ _ c => .inr (.inr (.inl c.pc))
  | .unwind _ _ c => .inr (.inr (.inr (RecipeReserveUnwindReset.control c)))

def step : Config → Config
  | .ready p [] d s => .identity p.level d s (SpanWordTransformMachine.start (.literal 1) p.template)
  | .ready p (()::u) d s => .descend u d (RecipeReserveDescentReset.start p.level p.template s)
  | .descend u d (.done p) => .bumpDepth ⟨()::p.level,p.template⟩ u d p.stack
  | .descend u d c => .descend u d (RecipeReserveDescentReset.step c)
  | .bumpDepth p u d s => .ready p u (()::d) s
  | .identity j d s ⟨.done,t,[],[],a⟩ => .back ⟨j,t⟩ d a s
  | .identity j d s c => .identity j d s (SpanWordTransformMachine.step c)
  | .back p [] a s => .done p a s
  | .back p (()::d) a s => .unwind p d (RecipeReserveUnwindReset.start s a)
  | .unwind p d (.done a s) => .back p d a s
  | .unwind p d c => .unwind p d (RecipeReserveUnwindReset.step c)
  | .done p a s => .done p a s

def start (j n : Tape) (t : Word) : Config := .ready ⟨j,t⟩ n [] []

def result : Config → Option Word
  | .done _ a _ => some a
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

theorem descend_lift (u d : Tape) (k : ℕ) (q z : RecipeReserveDescentReset.Config)
    (h : RecipeReserveDescentReset.Within k q z) : Within k (.descend u d q) (.descend u d z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.descend u d) RecipeReserveDescentReset.run RecipeReserveDescentReset.step
    (fun c => ∃ p, c=.done p) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem identity_lift (j d : Tape) (s : Stack) (k : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run k q=z) : Within k (.identity j d s q) (.identity j d s z) := by
  let stop : SpanWordTransformMachine.Config → Prop := fun c => ∃ t a, c=⟨.done,t,[],[],a⟩
  refine lift (.identity j d s) SpanWordTransformMachine.run SpanWordTransformMachine.step stop
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,a,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,tmp,rev,a⟩
    cases pc <;> try rfl
    cases tmp <;> cases rev <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem unwind_lift (p : Kept) (d : Tape) (k : ℕ) (q z : RecipeReserveUnwindReset.Config)
    (h : RecipeReserveUnwindReset.Within k q z) : Within k (.unwind p d q) (.unwind p d z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.unwind p d) RecipeReserveUnwindReset.run RecipeReserveUnwindReset.step
    (fun c => ∃ a s, c=.done a s) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,s,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

def price (w : ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 7*w+5
  | n+1 => RecipeReserveDescentReset.price w j + price w (j+1) n + RecipeReserveUnwindReset.price w + 5

set_option maxHeartbeats 700000 in
theorem physical_slice {w : ℕ} (t : Word) (ht : t.length=w) (j n : ℕ) (d : Tape) (s : Stack)
    (h : reserve j n<2^w) :
    Within (price w j n)
      (.ready ⟨List.replicate j (),t⟩ (List.replicate n ()) d s)
      (.back ⟨List.replicate (j+n) (),t⟩ d (bits w (reserve j n)) s) := by
  induction n generalizing j d s with
  | zero =>
    let u := List.replicate j ()
    have e0 : step (.ready ⟨u,t⟩ [] d s)=.identity u d s (SpanWordTransformMachine.start (.literal 1) t) := rfl
    have h0 := SpanWordTransformMachine.literal_input 1 t
    rw [ht] at h0
    have h1 := identity_lift u d s _ _ _ h0
    have e1 : step (.identity u d s ⟨.done,t,[],[],bits w 1⟩)=.back ⟨u,t⟩ d (bits w 1) s := rfl
    have h2 := join (join (one e0) h1) (one e1)
    simpa only [price,SpanWordTransformMachine.price,u,List.replicate_zero,Nat.add_zero,reserve,Finset.range_zero,Finset.prod_empty,
      show 1+(7*w+3)+1=7*w+5 by omega] using h2
  | succ n ih =>
    let u := List.replicate j ()
    let v := List.replicate n ()
    let a := baseFactor j^12
    let b := reserve (j+1) n
    let ss := RecipeReserveReturnStack.frame (bits w a) s
    let pEnd : Kept := ⟨List.replicate ((j+1)+n) (),t⟩
    have hab : a*b<2^w := by simpa only [a,b,reserve_succ] using h
    have hpos : 0<a := by unfold a baseFactor; positivity
    have ha := (Nat.le_mul_of_pos_right a (reserve_pos (j+1) n)).trans_lt hab
    have hb := (Nat.le_mul_of_pos_left b hpos).trans_lt hab
    have e0 : step (.ready ⟨u,t⟩ (()::v) d s)=.descend v d (RecipeReserveDescentReset.start u t s) := rfl
    have h0 := descend_lift v d _ _ _ (RecipeReserveDescentReset.physical_descent_reset t ht s ha)
    have e1 : run 2 (.descend v d (.done ⟨u,t,ss⟩))=
        .ready ⟨List.replicate (j+1) (),t⟩ v (()::d) ss := rfl
    have h1 := ih (j+1) (()::d) ss hb
    have e2 : step (.back pEnd (()::d) (bits w b) ss)=
        .unwind pEnd d (RecipeReserveUnwindReset.start ss (bits w b)) := rfl
    have h2 := unwind_lift pEnd d _ _ _ (RecipeReserveUnwindReset.physical_unwind_reset s ha hb hab)
    have e3 : step (.unwind pEnd d (.done (bits w (a*b)) s))=.back pEnd d (bits w (a*b)) s := rfl
    have hz := join (join (join (join (join (join (one e0) h0) (show Within 2 _ _ from ⟨2,le_rfl,e1⟩)) h1) (one e2)) h2) (one e3)
    have hcost : 1+RecipeReserveDescentReset.price w j+2+price w (j+1) n+1+RecipeReserveUnwindReset.price w+1=
        price w j (n+1) := by
      change _=RecipeReserveDescentReset.price w j+price w (j+1) n+RecipeReserveUnwindReset.price w+5
      omega
    rw [hcost] at hz
    simpa only [u,v,a,b,pEnd,reserve_succ,List.replicate_succ,
      show j+1+n=j+(n+1) by omega] using hz

theorem physical_reserve {w : ℕ} (t : Word) (ht : t.length=w) (j n : ℕ)
    (h : reserve j n<2^w) :
    Within (price w j n+1) (start (List.replicate j ()) (List.replicate n ()) t)
      (.done ⟨List.replicate (j+n) (),t⟩ (bits w (reserve j n)) []) :=
  join (physical_slice t ht j n [] [] h) (one rfl)

theorem physical_reserveCode {w : ℕ} (t : Word) (ht : t.length=w) (j n L : ℕ) (h : j+n≤L)
    (hw : 96*L^2+1≤w) :
    ∃ k≤price w j n+1,
      result (run k (start (List.replicate j ()) (List.replicate n ()) t))=
        some (bits w (reserveCode j n).val) := by
  have hf := (reserveCode_width j n L h).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [reserveCode_val] at hf ⊢
  obtain ⟨k,hk,he⟩ := physical_reserve t ht j n hf
  exact ⟨k,hk,by rw [he]; rfl⟩

def levelMajorant (w L : ℕ) :=
  10*L+(2*L+15)*RecipePowerMachine.localPrice w+40*w^2+110*w+103

theorem level_price_le (w : ℕ) {j L : ℕ} (h : j≤L) :
    RecipeReserveDescentReset.price w j+RecipeReserveUnwindReset.price w+5≤levelMajorant w L := by
  let q := RecipePowerMachine.localPrice w
  have ht : (2*j+3)*q+12*q=(2*j+15)*q := by
    exact (Nat.add_mul (2*j+3) 12 q).symm
  have hm := Nat.mul_le_mul_right q (show 2*j+15≤2*L+15 by omega)
  unfold RecipeReserveDescentReset.price RecipeReserveNodePush.price RecipeReserveLeafMachine.price
    RecipeBaseFactorMachine.price RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
    RecipeReserveUnwindReset.price RecipeReserveUnwind.price levelMajorant
  change 2*(5*j+6)+8+((2*j+3)*q+7*w+5)+20*w^2+62*w+36+14+
    (12*q+7*w+5)+2*w+3+6*w+4+(20*w^2+24*w+9+2*w+2)+5 ≤
    10*L+(2*L+15)*q+40*w^2+110*w+103
  omega

theorem price_majorant (w : ℕ) (j n L : ℕ) (h : j+n≤L) :
    price w j n≤7*w+5+n*levelMajorant w L := by
  induction n generalizing j with
  | zero => simp only [price,Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    have h0 := level_price_le w (show j≤L by omega)
    have h1 := ih (j+1) (by omega)
    change RecipeReserveDescentReset.price w j+price w (j+1) n+RecipeReserveUnwindReset.price w+5≤_
    rw [Nat.succ_mul n (levelMajorant w L)]
    omega

theorem physical_reserveCode_budget {w : ℕ} (t : Word) (ht : t.length=w) (j n L : ℕ)
    (h : j+n≤L) (hw : 96*L^2+1≤w) :
    ∃ k≤7*w+6+n*levelMajorant w L,
      result (run k (start (List.replicate j ()) (List.replicate n ()) t))=
        some (bits w (reserveCode j n).val) := by
  obtain ⟨k,hk,he⟩ := physical_reserveCode t ht j n L h hw
  have hp := price_majorant w j n L h
  exact ⟨k,by omega,he⟩

end Patience.Orders.Query.RecipeReserveMachine
