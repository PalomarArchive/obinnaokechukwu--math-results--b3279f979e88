module
public import Patience.OrdersRecipeGreedySuffixMachine
public import Patience.OrdersRecipeGreedyDigitMachine

/-! # One full original getFactors numeric layer
Generate the right suffix, run the literal short-circuit selector,
regenerate the selected factor exactly as getFactors does, update
the prefix by an actual product, and drain the retired numeric
operands. Output the selected digit for the physical list encoder. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyLayerMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Next where
  digit : Fin 13
  level : Tape
  remaining : Tape
  template : Word
  cap : Word
  product : Word

structure MulFrame where
  digit : Fin 13
  level : Tape
  remaining : Tape
  template : Word
  cap : Word
  suffix : Word

inductive Config
  | suffix (r c : Word) (q : RecipeGreedySuffixMachine.Config)
  | digit (n : Tape) (q : RecipeGreedyDigitMachine.Config)
  | renew (m : Fin 13) (n : Tape) (r c z : Word) (q : RecipeGeneratedExchangeReset.Config)
  | multiply (f : MulFrame) (q : RecipeReserveUnwind.Config)
  | clear (p : Next) (suffix product exchange : Word)
  | done (p : Next)

abbrev Control := RecipeGreedySuffixMachine.Control ⊕
  (RecipeGreedyDigitMachine.Control ⊕ ((Fin 13 × RecipeGeneratedExchangeReset.Control) ⊕
  ((Fin 13 × RecipeReserveUnwind.Control) ⊕ (Fin 13 × Bool))))

def control : Config → Control
  | .suffix _ _ c => .inl (RecipeGreedySuffixMachine.control c)
  | .digit _ c => .inr (.inl (RecipeGreedyDigitMachine.control c))
  | .renew m _ _ _ _ c => .inr (.inr (.inl (m,RecipeGeneratedExchangeReset.control c)))
  | .multiply f c => .inr (.inr (.inr (.inl (f.digit,RecipeReserveUnwind.control c))))
  | .clear p _ _ _ => .inr (.inr (.inr (.inr (p.digit,false))))
  | .done p => .inr (.inr (.inr (.inr (p.digit,true))))

def step : Config → Config
  | .suffix r c (.done j n t z) => .digit n (.ready 12 ⟨j,t,r,c,z⟩)
  | .suffix r c q => .suffix r c (RecipeGreedySuffixMachine.step q)
  | .digit n (.done m p) => .renew m n p.cap p.product p.suffix
      (RecipeGeneratedExchangeReset.start p.level p.template m)
  | .digit n q => .digit n (RecipeGreedyDigitMachine.step q)
  | .renew m n r c z (.done p) =>
      .multiply ⟨m,p.level,n,p.template,r,z⟩ (RecipeGreedyTrialArithmetic.productStart c p.factor)
  | .renew m n r c z q => .renew m n r c z (RecipeGeneratedExchangeReset.step q)
  | .multiply f (.done c e out []) =>
      .clear ⟨f.digit,f.level,f.remaining,f.template,f.cap,out⟩ f.suffix c e
  | .multiply f q => .multiply f (RecipeReserveUnwind.step q)
  | .clear p (_::z) c e => .clear p z c e
  | .clear p [] (_::c) e => .clear p [] c e
  | .clear p [] [] (_::e) => .clear p [] [] e
  | .clear p [] [] [] => .done p
  | q => q

def start (j n : Tape) (t r c : Word) : Config := .suffix r c (RecipeGreedySuffixMachine.start j n t)

def result : Config → Option (Fin 13 × Word)
  | .done p => some (p.digit,p.product)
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

theorem suffix_lift (r c : Word) (k : ℕ) (a b : RecipeGreedySuffixMachine.Config)
    (h : RecipeGreedySuffixMachine.Within k a b) : Within k (.suffix r c a) (.suffix r c b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.suffix r c) RecipeGreedySuffixMachine.run RecipeGreedySuffixMachine.step
    (fun c => ∃ p n t z, c=.done p n t z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,n,t,z,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)) i a b he
  exact ⟨l,hl.trans hi,eq⟩

theorem digit_lift (n : Tape) (k : ℕ) (a b : RecipeGreedyDigitMachine.Config)
    (h : RecipeGreedyDigitMachine.Within k a b) : Within k (.digit n a) (.digit n b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.digit n) RecipeGreedyDigitMachine.run RecipeGreedyDigitMachine.step
    (fun c => ∃ m a, c=.done m a) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨m,a,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) i a b he
  exact ⟨l,hl.trans hi,eq⟩

theorem renew_lift (m : Fin 13) (n : Tape) (r c z : Word) (k : ℕ) (a b : RecipeGeneratedExchangeReset.Config)
    (h : RecipeGeneratedExchangeReset.Within k a b) : Within k (.renew m n r c z a) (.renew m n r c z b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.renew m n r c z) RecipeGeneratedExchangeReset.run RecipeGeneratedExchangeReset.step
    (fun c => ∃ a, c=.done a) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) i a b he
  exact ⟨l,hl.trans hi,eq⟩

theorem multiply_lift (f : MulFrame) (k : ℕ) (a b : RecipeReserveUnwind.Config)
    (h : RecipeReserveUnwind.Within k a b) : Within k (.multiply f a) (.multiply f b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.multiply f) RecipeReserveUnwind.run RecipeReserveUnwind.step
    (fun c => ∃ a b x, c=.done a b x []) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,x,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | done a b out t => cases t <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)
      | _ => rfl) i a b he
  exact ⟨l,hl.trans hi,eq⟩

theorem physical_clear (p : Next) (z c e : Word) :
    run (z.length+c.length+e.length+1) (.clear p z c e)=.done p := by
  induction z with
  | cons u z ih =>
    rw [List.length_cons,show z.length+1+c.length+e.length+1=(z.length+c.length+e.length+1)+1 by omega]
    exact ih
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    induction c with
    | cons u c ih =>
      rw [List.length_cons,show c.length+1+e.length+1=(c.length+e.length+1)+1 by omega]
      exact ih
    | nil =>
      simp only [List.length_nil,Nat.zero_add]
      induction e with
      | nil => rfl
      | cons u e ih => exact ih

def price (w _L j n : ℕ) (m : Fin 13) := RecipeGreedySuffixMachine.price w j n+
  RecipeGreedyDigitMachine.price w j 12+RecipeGeneratedExchangeReset.price w j m+
  20*w^2+25*w+12

set_option maxRecDepth 2048 in
set_option maxHeartbeats 650000 in
theorem physical_layer (L R c j n : ℕ) (t : Word) (ht : t.length=W L R)
    (hc : 0<c) (hL : j+1+n≤L) (h : c*reserve j (n+1)≤R) :
    let w := W L R
    let z := reserve (j+1) n
    ∃ m : Fin 13, Within (price w L j n m)
      (start (List.replicate j ()) (List.replicate n ()) t (bits w R) (bits w c))
      (.done ⟨m,List.replicate j (),List.replicate n (),t,bits w R,bits w (c*exchange j m.val)⟩) ∧
      m.val=pick R c j z := by
  let w := W L R
  let z := reserve (j+1) n
  let r := bits w R
  let cv := bits w c
  let zv := bits w z
  let jv := List.replicate j ()
  let nv := List.replicate n ()
  let p : RecipeGreedyDigitMachine.Input := ⟨jv,t,r,cv,zv⟩
  have hb : c*baseFactor j^12*z≤R := by simpa only [reserve_succ,Nat.mul_assoc,z] using h
  have hz := reserve_pos (j+1) n
  have hj : j+1≤L := by omega
  have h0 := RecipeGreedySuffixMachine.physical_source_suffix L R j n hL t ht
  rw [reserveCode_val] at h0
  have H0 := suffix_lift r cv _ _ _ h0
  have e0 : step (.suffix r cv (.done jv nv t zv))=.digit nv (.ready 12 p) := rfl
  obtain ⟨m,h1,hm⟩ := RecipeGreedyDigitMachine.physical_digit L R c j z t ht hc hz hj hb
  have H1 := digit_lift nv _ _ _ h1
  have e1 : step (.digit nv (.done m p))=.renew m nv r cv zv (RecipeGeneratedExchangeReset.start jv t m) := rfl
  have h2 := RecipeGeneratedExchangeReset.physical_source_reset L R j hj t ht m
  rw [exchangeCode_val] at h2
  have H2 := renew_lift m nv r cv zv _ _ _ h2
  let a := exchange j m.val
  let b := bits w a
  let out := bits w (c*a)
  let f : MulFrame := ⟨m,jv,nv,t,r,zv⟩
  let q : Next := ⟨m,jv,nv,t,r,out⟩
  have e2 : step (.renew m nv r cv zv (.done ⟨jv,t,b⟩))=
    .multiply f (RecipeGreedyTrialArithmetic.productStart cv b) := rfl
  have hfit : c*a*z≤R := by
    unfold a
    rw [hm]
    exact Nat.findGreatest_spec (P := fun k => c*exchange j k*z≤R) (Nat.zero_le 12)
      (by simpa only [exchange_zero] using hb)
  have ha : 0<a := by unfold a exchange baseFactor raisedFactor; positivity
  have hcand := ((Nat.le_mul_of_pos_right (c*a) hz).trans hfit).trans_lt (capWidth L R)
  have h3 := RecipeGreedyTrialArithmetic.physical_product_ready
    ((Nat.le_mul_of_pos_right c ha).trans_lt hcand) ((Nat.le_mul_of_pos_left a hc).trans_lt hcand) hcand
  have H3 := multiply_lift f _ _ _ h3
  have e3 : step (.multiply f (.done cv b out []))=.clear q zv cv b := rfl
  have h4 := physical_clear q zv cv b
  simp only [zv,cv,b,bits_length] at h4
  have H4 : Within (w+w+w+1) _ _ := ⟨_,le_rfl,h4⟩
  have H := join (join (join (join (join (join (join (join H0 (one e0)) H1) (one e1)) H2)
    (one e2)) H3) (one e3)) H4
  have hp : RecipeGreedySuffixMachine.price w j n+1+RecipeGreedyDigitMachine.price w j 12+1+
    RecipeGeneratedExchangeReset.price w j m+1+(20*w^2+22*w+7)+1+(w+w+w+1)=price w L j n m := by
    unfold price; omega
  rw [hp] at H
  refine ⟨m,?_,hm⟩
  change Within (price w L j n m) (.suffix r cv (RecipeGreedySuffixMachine.start jv nv t)) (.done q)
  exact H

end Patience.Orders.Query.RecipeGreedyLayerMachine
