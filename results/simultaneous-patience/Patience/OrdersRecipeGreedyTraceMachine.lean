module
public import Patience.OrdersRecipeGreedyLayerMachine

/-! # Actual all-layer numeric traversal of getFactors
Consume the real remaining layer tape one token at a time; execute
each original layer and push one finite chosen digit onto a genuine
stack. Increment the real level tape in a separate instruction.
The output digits parameterize exactly the source ordered factors. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyTraceMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Digits := List (Fin 13)

structure Kept where
  level : Tape
  template : Word
  cap : Word
  product : Word

inductive Config
  | ready (p : Kept) (remaining : Tape) (digits : Digits)
  | layer (digits : Digits) (c : RecipeGreedyLayerMachine.Config)
  | advance (p : Kept) (remaining : Tape) (digits : Digits)
  | done (p : Kept) (digits : Digits)

abbrev Control := Fin 3 ⊕ RecipeGreedyLayerMachine.Control

def control : Config → Control
  | .ready _ _ _ => .inl 0
  | .advance _ _ _ => .inl 1
  | .done _ _ => .inl 2
  | .layer _ c => .inr (RecipeGreedyLayerMachine.control c)

def step : Config → Config
  | .ready p (()::n) d => .layer d (RecipeGreedyLayerMachine.start p.level n p.template p.cap p.product)
  | .ready p [] d => .done p d
  | .layer d (.done p) => .advance ⟨p.level,p.template,p.cap,p.product⟩ p.remaining (p.digit::d)
  | .layer d c => .layer d (RecipeGreedyLayerMachine.step c)
  | .advance p n d => .ready {p with level := ()::p.level} n d
  | .done p d => .done p d

def start (j n : Tape) (t r c : Word) : Config := .ready ⟨j,t,r,c⟩ n []

def result : Config → Option (Word × Digits)
  | .done p d => some (p.product,d)
  | _ => none

def trace (R : ℕ) : ℕ → ℕ → ℕ → Digits
  | 0,_,_ => []
  | n+1,j,c =>
    let m := pick R c j (reserve (j+1) n)
    ⟨m,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩::trace R n (j+1) (c*exchange j m)

def expand (j : ℕ) : Digits → List Factor
  | [] => []
  | m::d => exchangeList j m.val++expand (j+1) d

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

theorem expand_trace (R j n c : ℕ) : expand j (trace R n j c)=record R n j c := by
  induction n generalizing j c with
  | zero => rfl
  | succ n ih => simp only [trace,expand,record,ih]

theorem layer_lift (d : Digits) (k : ℕ) (a b : RecipeGreedyLayerMachine.Config)
    (h : RecipeGreedyLayerMachine.Within k a b) : Within k (.layer d a) (.layer d b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.layer d) RecipeGreedyLayerMachine.run RecipeGreedyLayerMachine.step
    (fun c => ∃ p, c=.done p) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) i a b he
  exact ⟨l,hl.trans hi,eq⟩

def layerMajorant (w L j n : ℕ) := ∑ m : Fin 13, RecipeGreedyLayerMachine.price w L j n m

theorem layer_price_le (w L j n : ℕ) (m : Fin 13) :
    RecipeGreedyLayerMachine.price w L j n m≤layerMajorant w L j n :=
  Finset.single_le_sum (f := fun m : Fin 13 => RecipeGreedyLayerMachine.price w L j n m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

def price (w L : ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => layerMajorant w L j n+price w L (j+1) n+3

set_option maxRecDepth 2048 in
set_option maxHeartbeats 650000 in
theorem physical_trace (L R : ℕ) (t : Word) (ht : t.length=W L R) (j n c : ℕ) (d : Digits)
    (hc : 0<c) (hL : j+n≤L) (h : c*reserve j n≤R) :
    let w := W L R
    Within (price w L j n) (.ready ⟨List.replicate j (),t,bits w R,bits w c⟩ (List.replicate n ()) d)
      (.done ⟨List.replicate (j+n) (),t,bits w R,bits w (pass R n j c)⟩ ((trace R n j c).reverse++d)) := by
  let w := W L R
  let r := bits w R
  induction n generalizing j c d with
  | zero => simpa only [price,Nat.add_zero,List.replicate_zero,pass,trace,List.reverse_nil,List.nil_append,r,w]
      using (show Within 1 (.ready ⟨List.replicate j (),t,r,bits w c⟩ [] d)
        (.done ⟨List.replicate j (),t,r,bits w c⟩ d) from one rfl)
  | succ n ih =>
    let jv := List.replicate j ()
    let nv := List.replicate n ()
    let cv := bits w c
    let z := reserve (j+1) n
    obtain ⟨m,hl,hm⟩ := RecipeGreedyLayerMachine.physical_layer L R c j n t ht hc (by omega) h
    let a := exchange j m.val
    let out := bits w (c*a)
    let p : Kept := ⟨jv,t,r,cv⟩
    let p' : Kept := ⟨jv,t,r,out⟩
    have e0 : step (.ready p (()::nv) d)=.layer d (RecipeGreedyLayerMachine.start jv nv t r cv) := rfl
    obtain ⟨k,hk,he⟩ := layer_lift d _ _ _ hl
    have H0 : Within (layerMajorant w L j n)
        (.layer d (RecipeGreedyLayerMachine.start jv nv t r cv))
        (.layer d (.done ⟨m,jv,nv,t,r,out⟩)) :=
      ⟨k,hk.trans (layer_price_le w L j n m),he⟩
    have e1 : run 2 (.layer d (.done ⟨m,jv,nv,t,r,out⟩))=
        .ready ⟨List.replicate (j+1) (),t,r,out⟩ nv (m::d) := rfl
    have hbase : c*baseFactor j^12*z≤R := by simpa only [z,reserve_succ,Nat.mul_assoc] using h
    have hp : c*a*z≤R := by
      unfold a
      rw [hm]
      exact Nat.findGreatest_spec (P := fun k => c*exchange j k*z≤R) (Nat.zero_le 12)
        (by simpa only [exchange_zero] using hbase)
    have ha : 0<a := by unfold a exchange baseFactor raisedFactor; positivity
    have HR := ih (j+1) (c*a) (m::d) (Nat.mul_pos hc ha) (by omega) hp
    have H := join (join (join (one e0) H0) (show Within 2 _ _ from ⟨2,le_rfl,e1⟩)) HR
    have hcost : 1+layerMajorant w L j n+2+price w L (j+1) n=price w L j (n+1) := by
      change _=layerMajorant w L j n+price w L (j+1) n+3
      omega
    rw [hcost] at H
    have hmd : m=⟨pick R c j z,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩ := Fin.ext hm
    simpa only [p,jv,nv,cv,z,a,r,w,show j+1+n=j+(n+1) by omega,hm,hmd,
      trace,pass,List.reverse_cons,List.append_assoc,List.singleton_append,List.replicate_succ] using H

theorem physical_getFactors_trace (L R : ℕ) (t : Word) (ht : t.length=W L R) (j n c : ℕ)
    (hc : 0<c) (hL : j+n≤L) (h : c*reserve j n≤R) :
    let w := W L R
    ∃ k≤price w L j n, ∃ d p,
      run k (start (List.replicate j ()) (List.replicate n ()) t (bits w R) (bits w c))=.done p d ∧
      p.product=bits w (pass R n j c) ∧ expand j d.reverse=(getFactors L R n j c).1 := by
  obtain ⟨k,hk,he⟩ := physical_trace L R t ht j n c [] hc hL h
  exact ⟨k,hk,(trace R n j c).reverse,
    ⟨List.replicate (j+n) (),t,bits (W L R) R,bits (W L R) (pass R n j c)⟩,
    by simpa only [start,List.append_nil] using he,rfl,
    by rw [List.reverse_reverse,expand_trace,(getFactors_spec L R n j c hc hL h).1]⟩

end Patience.Orders.Query.RecipeGreedyTraceMachine
