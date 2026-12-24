module
public import Patience.OrdersStartStockLogTM2
public import Patience.OrdersStartStockDyadicTM2

/-! # Complete physically initialized greedy product, standard stacks
The actual source log width owner and its spare zero move into the real
binary decode and dyadic power. The source cap, level and template remain
physically intact for the next greedy transition. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := StartStockLogTM2.Bank
abbrev Child := StartStockDyadicTM2.Bank
abbrev Bank := Prev ⊕ Child
set_option synthInstance.maxSize 4096 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Prev ⊕ Child))
abbrev Alphabet : Bank → Type
  | .inl k => StartStockLogTM2.Alphabet k
  | .inr k => StartStockDyadicTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := StartStockLogTM2.Register

inductive Phase
  | log (q : StartStockLogTM2.Phase)
  | dyadic (a : Bool) (q : StartStockDyadicTM2.Phase)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def logSlot (a : Bool) : Prev :=
  if a then .inr (.inr (.inr (.inr (.inl (.cap .out))))) else .inr (.inl .zero1)

def templateSlot : Child := .inr (.inr (.inl .src))

def home (a : Bool) (k : Child) : Σ j : Bank, StartStockDyadicTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .original => ⟨.inl (logSlot a),by cases a <;> exact Equiv.refl Bool⟩
  | .inr (.inr (.inl .src)) => ⟨.inl StartStockLogTM2.zeroKey,Equiv.refl Bool⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (a : Bool) (k : Child) : Bank := (home a k).1

private theorem slot_cases (a : Bool) (k : Child) :
    slot a k=if k=.inl .original then .inl (logSlot a)
      else if k=templateSlot then .inl StartStockLogTM2.zeroKey else .inr k := by
  cases k with
  | inl k => cases k <;> rfl
  | inr k =>
    cases k with
    | inl k => cases k <;> rfl
    | inr k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k <;> rfl

theorem slots_injective (a : Bool) : Injective (slot a) := by
  intro k l e
  rw [slot_cases,slot_cases] at e
  by_cases hk : k=.inl .original <;> by_cases hl : l=.inl .original <;>
    by_cases hc : k=templateSlot <;> by_cases hd : l=templateSlot <;>
    simp_all only [ite_true,ite_false,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
  all_goals cases a <;> simp_all [logSlot,templateSlot,StartStockLogTM2.zeroKey]

def logLayout : Layout StartStockLogTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def dyadicLayout (a : Bool) : Layout StartStockDyadicTM2.Alphabet Alphabet :=
  ⟨⟨slot a,slots_injective a⟩,fun k => (home a k).2⟩

def machine : Phase → Stmt
  | .log q => relocate logLayout Phase.log (fun r => .dyadic (r.getD false) (.decode (.wire .read)))
      (StartStockLogTM2.machine q)
  | .dyadic a q => relocate (dyadicLayout a) (Phase.dyadic a) (fun _ => .done) (StartStockDyadicTM2.machine q)
  | .done => .halt

def input (n : List Unit) (t cap : List Bool) (v : Register) : Cfg :=
  ⟨some (.log (.prev (.reserve .ready))),v,fun
    | .inl k => (StartStockLogTM2.input n t cap v).stk k
    | .inr _ => []⟩

def powerOut (s : Stacks) (a : Bool) : List Bool := StartStockDyadicTM2.powerOut (fun k => s (.inr k)) a

def exponentOut (s : Stacks) (a : Bool) : List Unit := StartStockDyadicTM2.countOut (fun k => s (.inr k)) a

theorem stack_calls (q : Phase) : stackCalls (machine q)≤2 := by
  cases q with
  | log q => rw [machine,relocate_calls];exact StartStockLogTM2.stack_calls q
  | dyadic a q => rw [machine,relocate_calls];exact (StartStockDyadicTM2.stack_calls q).trans (by decide)
  | done => exact Nat.zero_le _

private theorem logView (s : Stacks) (k : Prev) : project logLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem child_prepared (s : Stacks) (a : Bool) (x t : List Bool) (v : Register)
    (hx : StartStockLogTM2.countOut (fun k => s (.inl k)) a=x)
    (ht : s (.inl StartStockLogTM2.zeroKey)=t) (hf : ∀ k,s (.inr k)=[]) :
    project (dyadicLayout a) s=(StartStockDyadicTM2.initial x t v).stk := by
  funext k
  cases k with
  | inl k =>
    cases k with
    | original => cases a <;> (change List.map id _=x;rw [List.map_id_fun];exact hx)
    | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
  | inr k =>
    cases k with
    | inl k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
    | inr k =>
      cases k with
      | inl k =>
        cases k with
        | src => change List.map id (s (.inl StartStockLogTM2.zeroKey))=t;rw [List.map_id_fun];exact ht
        | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
      | inr k =>
        cases k with
        | inl k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
        | inr k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)

def price (w n : ℕ) := StartStockLogTM2.price w n+StartStockDyadicTM2.price w w+1

private theorem dyadic_price_mono {w m n : ℕ} (h : m≤n) :
    StartStockDyadicTM2.price w m≤StartStockDyadicTM2.price w n := by
  unfold StartStockDyadicTM2.price RecipeBinaryToUnaryMachine.price StartStockDyadicTailTM2.price
    RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
  gcongr

theorem encoded_start {w : ℕ} (n R : ℕ) (t : List Bool) (ht : t.length=w) (h2 : 2<2^w)
    (hR : R<2^w) (hn : stock n<2^w) (v : Register) :
    let b := Nat.log 2 (R/stock n)
    ∃ k≤price w n, ∃ s' : Stacks, ∃ a c,
      Ticks (TM2.step machine) k (input (List.replicate n ()) t (bits w R) v) ⟨none,some c,s'⟩ ∧
      powerOut s' c=bits w (2^b) ∧ exponentOut s' a=List.replicate b () ∧
      s' (.inl (.inl StartStockLogTM2.levelKey))=List.replicate n () ∧
      s' (.inl (.inl StartStockLogTM2.templateKey))=t ∧
      s' (.inl (.inl StartStockLogTM2.capKey))=bits w R := by
  intro b
  let u := List.replicate n ()
  let cap := bits w R
  let spare := bits w 0
  let x := bits w b
  let logInput := StartStockLogTM2.input u t cap v
  obtain ⟨i,hi,s,a,hI,hC,hL,hT,hR' ,hZ⟩ := StartStockLogTM2.encoded_log n R t ht h2 hR hn v
  have h0 : Related logLayout Phase.log (fun r => .dyadic (r.getD false) (.decode (.wire .read)))
      logInput (input u t cap v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [logView];rfl
  obtain ⟨p,hP,hQ,hF⟩ := halt_to_next logLayout Phase.log
    (fun r => .dyadic (r.getD false) (.decode (.wire .read)))
    StartStockLogTM2.machine machine (fun _ => rfl) hI h0
  have hPhys (k : Prev) : p (.inl k)=s k := by have e := congrFun hQ k; rwa [logView] at e
  have hCount : StartStockLogTM2.countOut (fun k => p (.inl k)) a=x := by cases a <;> exact (hPhys _).trans hC
  have hSpare : p (.inl StartStockLogTM2.zeroKey)=spare := (hPhys _).trans hZ
  have h1 : Related (dyadicLayout a) (Phase.dyadic a) (fun _ => .done)
      (StartStockDyadicTM2.initial x spare (some a))
      (⟨some (.dyadic a (.decode (.wire .read))),some a,p⟩ : Cfg) :=
    ⟨rfl,rfl,child_prepared p a x spare _ hCount hSpare (fun k => hF _ (by intro j eq;cases eq))⟩
  have hx : R/stock n<2^w := (Nat.div_le_self _ _).trans_lt hR
  have hb : b<w := by
    by_cases h : R/stock n=0
    · unfold b
      rw [h]
      change 0<w
      by_contra hw
      have he : w=0 := by omega
      have bad : 2<2^0 := he ▸ h2
      exact (by decide : ¬2<2^0) bad
    · exact Nat.log_lt_of_lt_pow h hx
  have hb' : 2^b<2^w := Nat.pow_lt_pow_right (by decide) hb
  obtain ⟨j,hj,r,e,c,hJ,hU,hPower,_,_⟩ := StartStockDyadicTM2.encoded_dyadic spare (bits_length _ _) h2 hb' (some a)
  obtain ⟨f,hS,hE,hN⟩ := halt_to_next (dyadicLayout a) (Phase.dyadic a) (fun _ => .done)
    StartStockDyadicTM2.machine machine (fun _ => rfl) hJ h1
  have hPower' : powerOut f c=bits w (2^b) := by
    cases c with
    | false =>
      have e := congrFun hE (.inr (.inr (.inr (.inl .a0))))
      change List.map id _=StartStockDyadicTM2.powerOut r false at e
      rw [List.map_id_fun] at e
      exact e.trans hPower
    | true =>
      have e := congrFun hE (.inr (.inr (.inr (.inl .a1))))
      change List.map id _=StartStockDyadicTM2.powerOut r true at e
      rw [List.map_id_fun] at e
      exact e.trans hPower
  have hExp : exponentOut f e=List.replicate b () := by
    cases e with
    | false =>
      have z := congrFun hE (.inl .a0)
      change List.map id _=StartStockDyadicTM2.countOut r false at z
      rw [List.map_id_fun] at z
      exact z.trans hU
    | true =>
      have z := congrFun hE (.inl .a1)
      change List.map id _=StartStockDyadicTM2.countOut r true at z
      rw [List.map_id_fun] at z
      exact z.trans hU
  have hKeep (k : StartStockQuotientTM2.Bank) :
      f (.inl (.inl k))=s (.inl k) := by
    have he : ∀ j, (Sum.inl (.inl k) : Bank)≠slot a j := by
      intro j
      rw [slot_cases]
      split
      · cases a <;> intro en <;> cases en
      · split <;> intro en <;> cases en
    exact (hN _ he).trans (hPhys _)
  have hEnd : Ticks (TM2.step machine) 1 ⟨some .done,some c,f⟩ ⟨none,some c,f⟩ := ticks_one rfl
  have hB := ticks_join hP hS
  have hj' := hj.trans (dyadic_price_mono hb.le)
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add hi hj') 1,f,e,c,ticks_join hB hEnd,
    hPower',hExp,(hKeep _).trans hL,(hKeep _).trans hT,(hKeep _).trans hR'⟩

end Patience.Orders.Query.StartStockTM2
