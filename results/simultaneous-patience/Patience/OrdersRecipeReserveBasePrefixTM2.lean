module
public import Patience.OrdersRecipeWorkspaceTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersRecipePowerTM2
public import Patience.OrdersRecipeBaseFactorMachine

/-! # Literal reserve base-factor prefix on standard stacks
Real unary workspace computation, two charged trims, source literal
three and the original repeated power, reusing output banks in place. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveBasePrefixTM2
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
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | seed (remaining : Bool) | work (q : RecipeWorkspaceTM2.Phase)
  | trim (remaining : Bool) | lit (q : SpanWordTransformTM2.Phase)
  | pow (q : RecipePowerTM2.Phase) | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def workLayout : Layout RecipeWorkspaceTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨fun j => .inr (.inl j),fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩,fun _ => Equiv.refl _⟩

def home (k : Pow) : Σ j : Bank, RecipePowerTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .exp => ⟨.inl .width,Equiv.refl Unit⟩
  | .inl .base => ⟨.inr (.inl .out),Equiv.refl Bool⟩
  | k => ⟨.inr (.inr k),Equiv.refl _⟩

def slot (k : Pow) : Bank := (home k).1

theorem slots_injective : Injective slot := by
  rintro (x|x) (y|y) h <;> cases x <;> cases y <;> simp_all [slot,home]

def powLayout : Layout RecipePowerTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def machine : Phase → Stmt
  | .seed false => .push (.inl .rounds) (fun _ => ()) (.goto (fun _ => .seed true))
  | .seed true => .push (.inl .rounds) (fun _ => ()) (.goto (fun _ => .work .outer))
  | .work q => relocate workLayout Phase.work (fun _ => .trim false) (RecipeWorkspaceTM2.machine q)
  | .trim false => .pop (.inl .width) (fun r _ => r) (.goto (fun _ => .trim true))
  | .trim true => .pop (.inl .width) (fun r _ => r) (.goto (fun _ => .lit (.take (.literal 3))))
  | .lit q => relocate litLayout Phase.lit (fun _ => .pow (.lit (.take (.literal 1)))) (SpanWordTransformTM2.machine q)
  | .pow q => relocate powLayout Phase.pow (fun _ => .done) (RecipePowerTM2.machine q)
  | .done => .halt

def owned (seed : List Unit) (t : List Bool) (r : List Unit) : Stacks
  | .inl .ell => seed
  | .inl .rounds => r
  | .inr (.inl .src) => t
  | _ => []

def initial (j : List Unit) (t : List Bool) (v : Register) : Cfg :=
  ⟨some (.seed false),v,owned j t []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | seed b | trim b => cases b <;> exact le_rfl
  | work p => rw [machine,relocate_calls];exact RecipeWorkspaceTM2.stack_calls p
  | lit p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
  | pow p => rw [machine,relocate_calls];exact RecipePowerTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem workView (s : Stacks) (j : Work) : project workLayout s j=s (.inl j) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem litView (s : Stacks) (j : Lit) : project litLayout s j=s (.inr (.inl j)) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def powResult (s : Stacks) (a : Bool) : List Bool :=
  if a then s (.inr (.inr (.inl .a1))) else s (.inr (.inr (.inl .a0)))

def terminal (j : List Unit) (t b out : List Bool) (a : Bool) : Stacks
  | .inl .ell => j
  | .inl .rounds => [(),()]
  | .inl .saveEll | .inl .saveRounds | .inl .width => []
  | .inr (.inl .src) => t
  | .inr (.inl .out) => b
  | .inr (.inl .save) | .inr (.inl .rev) => []
  | .inr (.inr (.inl .exp)) | .inr (.inr (.inl .base)) => []
  | .inr (.inr k) => RecipePowerTM2.stackWords a [] b out k

def price (j w : ℕ) :=
  RecipeWorkspaceTapeMachine.price j 2+RecipePowerMachine.price w (2*j+3)+7*w+12

theorem encoded_base_power {j w : ℕ} (t : List Bool) (ht : t.length=w)
    (h3 : 3<2^w) (hpow : 3^(2*j+3)<2^w) (v : Register) :
    ∃ k≤price j w, ∃ s' : Stacks, ∃ a,
      Ticks (TM2.step machine) k (initial (List.replicate j ()) t v) ⟨none,some a,s'⟩ ∧
      s' (.inl .ell)=List.replicate j () ∧ s' (.inl .rounds)=[(),()] ∧
      s' (.inr (.inl .src))=t ∧ s' (.inr (.inl .out))=bits w 3 ∧
      powResult s' a=bits w (3^(2*j+3)) ∧
      s'=terminal (List.replicate j ()) t (bits w 3) (bits w (3^(2*j+3))) a := by
  let u := List.replicate j ()
  let b := bits w 3
  let e := 2*j+3
  let exp := List.replicate e ()
  let ini := initial u t v
  let c₀ : Cfg := ⟨some (.work .outer),v,owned u t [(),()]⟩
  have seed : Ticks (TM2.step machine) 2 ini c₀ := by
    have f (r : List Unit) (q q' : Phase) (h : machine q=
        .push (.inl .rounds) (fun _ => ()) (.goto (fun _ => q'))) :
        TM2.step machine ⟨some q,v,owned u t r⟩=some ⟨some q',v,owned u t (()::r)⟩ := by
      simp only [TM2.step,h,TM2.stepAux,Option.some.injEq]
      congr 1; funext k; cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k with
        | inl k => cases k <;> rfl
        | inr k => rfl
    exact .cons (f [] (.seed false) (.seed true) rfl)
      (ticks_one (f [()] (.seed true) (.work .outer) rfl))
  have h0 : Related workLayout Phase.work (fun _ => .trim false)
      (RecipeWorkspaceTM2.active (RecipeWorkspaceTapeMachine.start u [(),()]) v) c₀ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [workView]; cases k <;> rfl
  obtain ⟨i,hi,x,hI⟩ := RecipeWorkspaceTM2.encoded_width j 2 v
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next workLayout Phase.work (fun _ => .trim false)
    RecipeWorkspaceTM2.machine machine (fun _ => rfl) hI h0
  have hE : s (.inl .width)=()::()::exp := by
    have z := congrFun hP RecipeWorkspaceTM2.Bank.width
    rw [workView] at z
    change s (.inl .width)=List.replicate (j*2+5) () at z
    rw [show j*2+5=(e+1)+1 by unfold e; omega] at z
    exact z
  let p := update s (.inl .width) (()::exp)
  let q := update s (.inl .width) exp
  have s0 : TM2.step machine ⟨some (.trim false),x,s⟩=
      some ⟨some (.trim true),x,p⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,hE]
    rfl
  have s1 : TM2.step machine ⟨some (.trim true),x,p⟩=
      some ⟨some (.lit (.take (.literal 3))),x,q⟩ := by
    simp only [TM2.step,machine,TM2.stepAux]
    have hp : p (.inl .width)=()::exp := Function.update_self _ _ _
    rw [hp]
    change some (⟨some (.lit (.take (.literal 3))),x,update p (.inl .width) exp⟩ : Cfg)=_
    simp only [p,q,Function.update_idem]
  have trim : Ticks (TM2.step machine) 2 ⟨some (.trim false),x,s⟩
      ⟨some (.lit (.take (.literal 3))),x,q⟩ := .cons s0 (ticks_one s1)
  have qWork (j : Work) (h : j≠.width) : q (.inl j)=s (.inl j) :=
    Function.update_of_ne (by exact fun z => h (Sum.inl_injective z)) _ _
  have qOther (k : Lit ⊕ Pow) : q (.inr k)=c₀.stk (.inr k) := by
    have en : Sum.inr k≠(Sum.inl RecipeWorkspaceTM2.Bank.width : Bank) := by simp
    change (update s (.inl .width) exp) (.inr k)=_
    rw [Function.update_of_ne en]
    exact hF _ (by intro j e';cases e')
  have h1 : Related litLayout Phase.lit (fun _ => .pow (.lit (.take (.literal 1))))
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 3) t) x)
      (⟨some (.lit (.take (.literal 3))),x,q⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [litView]
    cases k <;> exact qOther _
  obtain ⟨k,hk,y,hK⟩ := SpanWordTransformTM2.encoded_literal 3 t x
  rw [ht] at hk hK
  obtain ⟨m,hM,hQ,hG⟩ := halt_to_next litLayout Phase.lit (fun _ => .pow (.lit (.take (.literal 1))))
    SpanWordTransformTM2.machine machine (fun _ => rfl) hK h1
  have hBase : m (.inr (.inl .out))=b := by
    have z := congrFun hQ SpanWordTransformTM2.Bank.out
    rwa [litView] at z
  have hTemplate : m (.inr (.inl .src))=t := by
    have z := congrFun hQ SpanWordTransformTM2.Bank.src
    rwa [litView] at z
  have hCount : m (.inl .width)=exp :=
    (hG _ (by intro k en; cases en)).trans (show q (.inl .width)=exp from Function.update_self _ _ _)
  have hFresh (k : Pow) : m (.inr (.inr k))=[] :=
    (hG _ (by intro j en;cases en)).trans (qOther _)
  obtain ⟨l,hl,hL⟩ := RecipePowerTM2.encoded_source_power h3 (by decide) hpow y
  have h2 : Related powLayout Phase.pow (fun _ => .done) (RecipePowerTM2.initial exp b y)
      (⟨some (.pow (.lit (.take (.literal 1)))),y,m⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k =>
      cases k with
      | exp => change List.map id (m (.inl .width))=exp; rw [List.map_id_fun];exact hCount
      | base => change List.map id (m (.inr (.inl .out)))=b;rw [List.map_id_fun];exact hBase
      | _ => change List.map id (m (.inr (.inr _)))=[];rw [hFresh];rfl
    | inr k => cases k <;> (change List.map id (m (.inr (.inr _)))=[];rw [hFresh];rfl)
  obtain ⟨f,hV,hZ,hJ⟩ := halt_to_next powLayout Phase.pow (fun _ => .done)
    RecipePowerTM2.machine machine (fun _ => rfl) hL h2
  let a := RecipePowerLoopTM2.outputSide e false
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,some a,f⟩ ⟨none,some a,f⟩ := ticks_one rfl
  have hFO (j : Work) (h : j≠.width) : f (.inl j)=s (.inl j) := by
    have ne : ∀ k, Sum.inl j≠slot k := by
      rintro (k|k) <;> cases k <;> intro z
      all_goals first | exact h (Sum.inl_injective z) | cases z
    exact (hJ _ ne).trans ((hG _ (by intro k en;cases en)).trans (qWork _ h))
  have hLevel : f (.inl .ell)=u :=
    (hFO _ (by decide)).trans (by have z := congrFun hP RecipeWorkspaceTM2.Bank.ell; rwa [workView] at z)
  have hRounds : f (.inl .rounds)=[(),()] :=
    (hFO _ (by decide)).trans (by have z := congrFun hP RecipeWorkspaceTM2.Bank.rounds; rwa [workView] at z)
  have hT : f (.inr (.inl .src))=t := by
    exact (hJ _ (by rintro (k|k) <;> cases k <;> intro z <;> cases z)).trans hTemplate
  have hB : f (.inr (.inl .out))=b := by
    have z := congrFun hZ (Sum.inl RecipePowerLoopTM2.Bank.base)
    change List.map id (f (.inr (.inl .out)))=b at z
    rwa [List.map_id_fun] at z
  have hOut : powResult f a=bits w (3^e) := by
    cases ha : a
    · have z := congrFun hZ (Sum.inl RecipePowerLoopTM2.Bank.a0)
      change List.map id (f (.inr (.inr (.inl .a0))))=RecipePowerTM2.stackWords a [] b (bits w (3^e)) (.inl .a0) at z
      rw [List.map_id_fun,ha] at z
      exact z
    · have z := congrFun hZ (Sum.inl RecipePowerLoopTM2.Bank.a1)
      change List.map id (f (.inr (.inr (.inl .a1))))=RecipePowerTM2.stackWords a [] b (bits w (3^e)) (.inl .a1) at z
      rw [List.map_id_fun,ha] at z
      exact z
  have hFrame : f=terminal u t b (bits w (3^e)) a := by
    funext k
    cases k with
    | inl k =>
      cases k with
      | ell => exact hLevel
      | rounds => exact hRounds
      | width =>
        have z := congrFun hZ (Sum.inl RecipePowerLoopTM2.Bank.exp)
        change List.map id (f (.inl .width))=[] at z
        rwa [List.map_id_fun] at z
      | saveEll =>
        rw [hFO .saveEll (by decide)]
        have z := congrFun hP RecipeWorkspaceTM2.Bank.saveEll
        rwa [workView] at z
      | saveRounds =>
        rw [hFO .saveRounds (by decide)]
        have z := congrFun hP RecipeWorkspaceTM2.Bank.saveRounds
        rwa [workView] at z
    | inr k =>
      cases k with
      | inl k =>
        cases k with
        | src => exact hT
        | out => exact hB
        | save =>
          rw [hJ (.inr (.inl .save)) (by rintro (j|j) <;> cases j <;> intro z <;> cases z)]
          have z := congrFun hQ SpanWordTransformTM2.Bank.save
          rwa [litView] at z
        | rev =>
          rw [hJ (.inr (.inl .rev)) (by rintro (j|j) <;> cases j <;> intro z <;> cases z)]
          have z := congrFun hQ SpanWordTransformTM2.Bank.rev
          rwa [litView] at z
      | inr k =>
        have z := congrFun hZ k
        cases k with
        | inl k =>
          cases k with
          | exp =>
            exact (hJ _ (by rintro (j|j) <;> cases j <;> intro en <;> cases en)).trans (hFresh _)
          | base =>
            exact (hJ _ (by rintro (j|j) <;> cases j <;> intro en <;> cases en)).trans (hFresh _)
          | _ => change List.map id _=_ at z; rw [List.map_id_fun] at z; exact z
        | inr k =>
          cases k <;> (change List.map id _=_ at z; rw [List.map_id_fun] at z; exact z)
  have hA := ticks_join seed hS
  have hB' := ticks_join hA trim
  have hC := ticks_join hB' hM
  have hD := ticks_join hC hV
  refine ⟨_,?_,f,a,ticks_join hD stop,hLevel,hRounds,hT,hB,hOut,hFrame⟩
  unfold price
  omega

end Patience.Orders.Query.RecipeReserveBasePrefixTM2
