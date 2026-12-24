module
public import Patience.OrdersRecipeExchangeRecordMachine
public import Patience.OrdersRecipeGreedyTraceMachine

/-! # Physical forward emission of all genuine selected greedy digits
Read one finite digit at a time and generate that exact exchangeList
record group at the current actual unary index. Push one level token
between layers. The result is a real right-to-left tensor-preparer
stream, not a list of preselected encoded input records. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedySuffixRecordsMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Digits := List (Fin 13)
abbrev Payload := List TensorStreamGenerator.Symbol

inductive Config
  | ready (j : Tape) (t : Word) (d : Digits) (out : Payload)
  | emit (d : Digits) (c : RecipeExchangeRecordMachine.Config)
  | advance (j : Tape) (t : Word) (d : Digits) (out : Payload)
  | done (j : Tape) (t : Word) (out : Payload)

abbrev Control := Fin 3 ⊕ RecipeExchangeRecordMachine.Control

def control : Config → Control
  | .ready _ _ _ _ => .inl 0
  | .advance _ _ _ _ => .inl 1
  | .done _ _ _ => .inl 2
  | .emit _ c => .inr (RecipeExchangeRecordMachine.control c)

def step : Config → Config
  | .ready j t (m::ds) out => .emit ds (RecipeExchangeRecordMachine.start m j t out)
  | .ready j t [] out => .done j t out
  | .emit ds (.raised (.done j t out)) => .advance j t ds out
  | .emit ds c => .emit ds (RecipeExchangeRecordMachine.step c)
  | .advance j t ds out => .ready (()::j) t ds out
  | c => c

def result : Config → Option Payload
  | .done _ _ out => some out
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

theorem emit_lift (d : Digits) (k : ℕ) (a b : RecipeExchangeRecordMachine.Config)
    (h : RecipeExchangeRecordMachine.Within k a b) : Within k (.emit d a) (.emit d b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.emit d) RecipeExchangeRecordMachine.run RecipeExchangeRecordMachine.step
    (fun c => ∃ j t o, c=.raised (.done j t o)) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨j,t,o,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | raised q => cases q <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)
      | base _ _ => rfl) i a b he
  exact ⟨l,hl.trans hi,eq⟩

def price (s : ℕ) (j : ℕ) : Digits → ℕ
  | [] => 1
  | m::d => RecipeExchangeRecordMachine.price s j m+price s (j+1) d+3

theorem paley_size_fit (L R j : ℕ) (hj : j+1≤L) :
    size (.paley (j+1))<2^(W L R+1) ∧ size (.paley j)<2^(W L R+1) := by
  obtain ⟨h0,h1⟩ := RecipeGeneratedExchange.source_factor_fits L R j hj
  have h : 2^(W L R)≤2^(W L R+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_⟩
  · have hp : size (.paley (j+1))≤baseFactor j := by
      change 3^(2*(j+1)+1)+1≤4*(3^(2*(j+1)+1)+1)
      omega
    exact (hp.trans_lt h0).trans_le h
  · have hp : size (.paley j)≤raisedFactor j := by
      change 3^(2*j+1)+1≤36*(3^(2*j+1)+1)
      omega
    exact (hp.trans_lt h1).trans_le h

set_option maxHeartbeats 500000 in
theorem physical_expand (L R j : ℕ) (t : Word) (ht : t.length=W L R+1) (d : Digits) (h : j+d.length≤L)
    (tail : Payload) :
    let w := W L R
    Within (price (w+1) j d) (.ready (List.replicate j ()) t d tail)
      (.done (List.replicate (j+d.length) ()) t
        (TensorStreamGenerator.input w (RecipeGreedyTraceMachine.expand j d)++tail)) := by
  let w := W L R
  induction d generalizing j tail with
  | nil =>
    simpa only [price,List.length_nil,Nat.add_zero,RecipeGreedyTraceMachine.expand,TensorStreamGenerator.input,
      List.nil_append] using (show Within 1 (.ready (List.replicate j ()) t [] tail)
      (.done (List.replicate j ()) t tail) from one rfl)
  | cons m d ih =>
    let u := List.replicate j ()
    let x := TensorStreamGenerator.input w (exchangeList j m.val)++tail
    have hj : j+1≤L := by rw [List.length_cons] at h; omega
    have hd : j+1+d.length≤L := by rw [List.length_cons] at h; omega
    obtain ⟨hb,hr⟩ := paley_size_fit L R j hj
    have e0 : step (.ready u t (m::d) tail)=.emit d (RecipeExchangeRecordMachine.start m u t tail) := rfl
    have h0 := emit_lift d _ _ _ (RecipeExchangeRecordMachine.physical_exchange_records m t ht tail hb hr)
    have e1 : run 2 (.emit d (.raised (.done u t x)))=.ready (List.replicate (j+1) ()) t d x := rfl
    have h1 := ih (j+1) hd x
    have H := join (join (join (one e0) h0) (show Within 2 _ _ from ⟨2,le_rfl,e1⟩)) h1
    have hp : 1+RecipeExchangeRecordMachine.price (w+1) j m+2+price (w+1) (j+1) d=price (w+1) j (m::d) := by
      change _=RecipeExchangeRecordMachine.price (w+1) j m+price (w+1) (j+1) d+3
      omega
    rw [hp] at H
    simpa only [w,u,x,RecipeGreedyTraceMachine.expand,RecipeRecordGroupMachine.source_input_append,
      List.append_assoc,List.length_cons,show j+1+d.length=j+(d.length+1) by omega] using H

end Patience.Orders.Query.RecipeGreedySuffixRecordsMachine
