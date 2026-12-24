module
public import Patience.OrdersRecipeWorkspaceTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersRecipePowerTM2
public import Patience.OrdersRecipeStartStockMachine

/-! # Exact dyadic tail from the physically decoded unary count
Preserve the original owner while the actual workspace machine builds
a second unary copy. Trim five real tokens, form literal two in the
existing zero-template owner, and run original exponentiation. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockDyadicTailTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Work := RecipeWorkspaceTM2.Bank
abbrev Lit := SpanWordTransformTM2.Bank
abbrev Pow := RecipePowerTM2.Bank
abbrev Bank := Work ⊕ (Lit ⊕ Pow)
abbrev Alphabet : Bank → Type
  | .inl k => RecipeWorkspaceTM2.Alphabet k
  | .inr (.inl k) => SpanWordTransformTM2.Alphabet k
  | .inr (.inr k) => RecipePowerTM2.Alphabet k
abbrev Register := RecipePowerTM2.Register
abbrev Stacks := ∀ j : Bank,List (Alphabet j)

inductive Phase
  | seed | work (q : RecipeWorkspaceTM2.Phase)
  | trim (n : Fin 6) | lit (q : SpanWordTransformTM2.Phase)
  | pow (q : RecipePowerTM2.Phase) | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def workLayout : Layout RecipeWorkspaceTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨fun k => .inr (.inl k),fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩,fun _ => Equiv.refl _⟩

def home (k : Pow) : Σ j : Bank, RecipePowerTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .exp => ⟨.inl .width,Equiv.refl Unit⟩
  | .inl .base => ⟨.inr (.inl .out),Equiv.refl Bool⟩
  | k => ⟨.inr (.inr k),Equiv.refl _⟩

def slot (k : Pow) : Bank := (home k).1
theorem slots_injective : Injective slot := by
  rintro (k|k) (l|l) e <;> cases k <;> cases l <;> simp_all [slot,home]

def powLayout : Layout RecipePowerTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def machine : Phase → Stmt
  | .seed => .push (.inl .rounds) (fun _ => ()) (.goto (fun _ => .work .outer))
  | .work q => relocate workLayout Phase.work (fun _ => .trim 5) (RecipeWorkspaceTM2.machine q)
  | .trim n => if h : n.val=0 then .goto (fun _ => .lit (.take (.literal 2)))
      else .pop (.inl .width) (fun v _ => v) (.goto (fun _ => .trim ⟨n.val-1,by omega⟩))
  | .lit q => relocate litLayout Phase.lit (fun _ => .pow (.lit (.take (.literal 1))))
      (SpanWordTransformTM2.machine q)
  | .pow q => relocate powLayout Phase.pow (fun _ => .done) (RecipePowerTM2.machine q)
  | .done => .halt

def owned (u count : List Unit) (t : List Bool) : Stacks
  | .inl .ell => u
  | .inl .rounds => count
  | .inr (.inl .src) => t
  | _ => []

def initial (u : List Unit) (t : List Bool) (v : Register) : Cfg :=
  ⟨some .seed,v,owned u [] t⟩

def result (s : Stacks) (a : Bool) : List Bool :=
  if a then s (.inr (.inr (.inl .a1))) else s (.inr (.inr (.inl .a0)))

def price (w n : ℕ) := RecipeWorkspaceTapeMachine.price n 1+RecipePowerMachine.price w n+7*w+15

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | seed => exact le_rfl
  | work q => rw [machine,relocate_calls];exact RecipeWorkspaceTM2.stack_calls q
  | trim n =>
    simp only [machine]
    split
    · exact Nat.zero_le _
    · exact le_rfl
  | lit q => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls q
  | pow q => rw [machine,relocate_calls];exact RecipePowerTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem workView (s : Stacks) (k : Work) : project workLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem litView (s : Stacks) (k : Lit) : project litLayout s k=s (.inr (.inl k)) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem trim (n : ℕ) (hn : n<6) (s : Stacks) (t : List Unit) (v : Register)
    (h : s (.inl .width)=List.replicate n ()++t) :
    Ticks (TM2.step machine) (n+1) ⟨some (.trim ⟨n,hn⟩),v,s⟩
      ⟨some (.lit (.take (.literal 2))),v,update s (.inl .width) t⟩ := by
  induction n generalizing s with
  | zero =>
    change s (.inl .width)=t at h
    have hu : update s (.inl .width) t=s := by rw [←h];exact Function.update_eq_self _ _
    rw [hu]
    exact ticks_one rfl
  | succ n ih =>
    let f := update s (.inl .width) (List.replicate n ()++t)
    have hs : TM2.step machine ⟨some (.trim ⟨n+1,hn⟩),v,s⟩=
        some (⟨some (.trim ⟨n,by omega⟩),v,f⟩ : Cfg) := by
      rw [TM2.step]
      have hm : machine (.trim ⟨n+1,hn⟩)=
          .pop (.inl .width) (fun v _ => v) (.goto (fun _ => .trim ⟨n,by omega⟩)) := rfl
      rw [hm]
      simp only [TM2.stepAux,h,List.replicate_succ,List.cons_append,List.tail_cons]
      rfl
    have he : f (.inl .width)=List.replicate n ()++t := Function.update_self _ _ _
    have hk := ih (by omega) f he
    have eq : update f (.inl .width) t=update s (.inl .width) t := Function.update_idem _ _ _
    have hk' := congrArg (fun q : Stacks => (⟨some (.lit (.take (.literal 2))),v,q⟩ : Cfg)) eq ▸ hk
    exact .cons hs hk'

theorem encoded_dyadic_tail {w n : ℕ} (t : List Bool) (ht : t.length=w)
    (h2 : 2<2^w) (hn : 2^n<2^w) (v : Register) :
    ∃ k≤price w n, ∃ s' : Stacks, ∃ a,
      Ticks (TM2.step machine) k (initial (List.replicate n ()) t v) ⟨none,some a,s'⟩ ∧
      result s' a=bits w (2^n) ∧ s' (.inl .ell)=List.replicate n () ∧ s' (.inr (.inl .src))=t := by
  let u := List.replicate n ()
  let b := bits w 2
  let out := bits w (2^n)
  let f : Cfg := ⟨some (.work .outer),v,owned u [()] t⟩
  have seed : Ticks (TM2.step machine) 1 (initial u t v) f := by
    apply ticks_one
    simp only [initial,f,TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k with | inl k => cases k <;> rfl | inr k => rfl
  have h0 : Related workLayout Phase.work (fun _ => .trim 5)
      (RecipeWorkspaceTM2.active (RecipeWorkspaceTapeMachine.start u [()]) v) f := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [workView];cases k <;> rfl
  obtain ⟨i,hi,y,hI⟩ := RecipeWorkspaceTM2.encoded_width n 1 v
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next workLayout Phase.work (fun _ => .trim 5)
    RecipeWorkspaceTM2.machine machine (fun _ => rfl) hI h0
  have hWidth : s (.inl .width)=List.replicate 5 ()++u := by
    have e := congrFun hP RecipeWorkspaceTM2.Bank.width
    rw [workView] at e
    change s (.inl .width)=List.replicate (n*1+5) () at e
    rw [List.replicate_append_replicate]
    simpa only [Nat.mul_one,Nat.add_comm,u] using e
  let p := update s (.inl .width) u
  have hx : Ticks (TM2.step machine) 6 ⟨some (.trim 5),y,s⟩
      ⟨some (.lit (.take (.literal 2))),y,p⟩ :=
    trim 5 (by decide) s u y hWidth
  have pView (k : Lit ⊕ Pow) : p (.inr k)=f.stk (.inr k) := by
    have ne : (Sum.inr k : Bank)≠.inl .width := by intro eq;cases eq
    exact (Function.update_of_ne ne u s).trans (hF _ (by intro k eq;cases eq))
  have h1 : Related litLayout Phase.lit (fun _ => .pow (.lit (.take (.literal 1))))
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 2) t) y)
      (⟨some (.lit (.take (.literal 2))),y,p⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [litView];cases k <;> exact pView _
  obtain ⟨j,hj,z,hJ⟩ := SpanWordTransformTM2.encoded_literal 2 t y
  rw [ht] at hj hJ
  obtain ⟨g,hG,hQ,hH⟩ := halt_to_next litLayout Phase.lit (fun _ => .pow (.lit (.take (.literal 1))))
    SpanWordTransformTM2.machine machine (fun _ => rfl) hJ h1
  have hBase : g (.inr (.inl .out))=b := by have e := congrFun hQ SpanWordTransformTM2.Bank.out; rwa [litView] at e
  have hT : g (.inr (.inl .src))=t := by have e := congrFun hQ SpanWordTransformTM2.Bank.src; rwa [litView] at e
  have hCount : g (.inl .width)=u :=
    (hH _ (by intro k eq;cases eq)).trans (show p (.inl .width)=u from Function.update_self _ _ _)
  have hFresh (k : Pow) : g (.inr (.inr k))=[] := (hH _ (by intro j eq;cases eq)).trans (pView _)
  obtain ⟨k,hk,hK⟩ := RecipePowerTM2.encoded_source_power h2 (by decide) hn z
  let a := RecipePowerLoopTM2.outputSide n false
  have h2' : Related powLayout Phase.pow (fun _ => .done) (RecipePowerTM2.initial u b z)
      (⟨some (.pow (.lit (.take (.literal 1)))),z,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k =>
      cases k with
      | exp => change List.map id (g (.inl .width))=u;rw [List.map_id_fun];exact hCount
      | base => change List.map id (g (.inr (.inl .out)))=b;rw [List.map_id_fun];exact hBase
      | _ => change List.map id (g (.inr (.inr _)))=[];rw [hFresh];rfl
    | inr k => cases k <;> (change List.map id (g (.inr (.inr _)))=[];rw [hFresh];rfl)
  obtain ⟨p',hU,hZ,hN⟩ := halt_to_next powLayout Phase.pow (fun _ => .done)
    RecipePowerTM2.machine machine (fun _ => rfl) hK h2'
  have hOut : result p' a=out := by
    cases e : a with
    | false =>
      have z := congrFun hZ (Sum.inl RecipePowerLoopTM2.Bank.a0)
      change List.map id (p' (.inr (.inr (.inl .a0))))=RecipePowerTM2.stackWords a [] b out (.inl .a0) at z
      rw [List.map_id_fun,e] at z
      exact z
    | true =>
      have z := congrFun hZ (Sum.inl RecipePowerLoopTM2.Bank.a1)
      change List.map id (p' (.inr (.inr (.inl .a1))))=RecipePowerTM2.stackWords a [] b out (.inl .a1) at z
      rw [List.map_id_fun,e] at z
      exact z
  have hLevel : p' (.inl .ell)=u := by
    have e := congrFun hP RecipeWorkspaceTM2.Bank.ell
    rw [workView] at e
    exact (hN _ (by rintro (l|l) <;> cases l <;> intro eq <;> cases eq)).trans
      ((hH _ (by intro l eq;cases eq)).trans ((Function.update_of_ne (by decide : (Sum.inl .ell : Bank)≠.inl .width) u s).trans e))
  have hTemplate : p' (.inr (.inl .src))=t :=
    (hN _ (by rintro (l|l) <;> cases l <;> intro eq <;> cases eq)).trans hT
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,some a,p'⟩ ⟨none,some a,p'⟩ := ticks_one rfl
  have hA := ticks_join seed hS
  have hD := ticks_join hA hx
  have hE := ticks_join hD hG
  have hK' := ticks_join hE hU
  refine ⟨_,?_,p',a,ticks_join hK' stop,hOut,hLevel,hTemplate⟩
  unfold price
  omega

end Patience.Orders.Query.StartStockDyadicTailTM2
