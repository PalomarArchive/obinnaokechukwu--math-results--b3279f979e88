module
public import Patience.OrdersStartStockQuotientTM2
public import Patience.OrdersStartStockLogTailTM2

/-! # Complete source startStock logarithm, standard finite program
Carry the actual quotient, widened stock, and physical width from real
source reserve and division into the literal base-two log tail. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockLogTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := StartStockQuotientTM2.Bank
abbrev Child := StartStockLogTailTM2.Bank
abbrev Bank := Prev ⊕ Child
set_option synthInstance.maxSize 4096 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Prev ⊕ Child))
abbrev Alphabet : Bank → Type
  | .inl k => StartStockQuotientTM2.Alphabet k
  | .inr k => StartStockLogTailTM2.Alphabet k
abbrev Register := StartStockQuotientTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

inductive Phase
  | prev (q : StartStockQuotientTM2.Phase)
  | log (q : StartStockLogTailTM2.Phase)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def prevLayout : Layout StartStockQuotientTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def home (k : Child) : Σ j : Bank, StartStockLogTailTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .raw => ⟨.inl (.inr .count),Equiv.refl Unit⟩
  | .inr (.inl .src) => ⟨.inl (.inr .wide),Equiv.refl Bool⟩
  | .inr (.inr (.inl .a0)) => ⟨.inl (.inr .quotient),Equiv.refl Bool⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (k : Child) : Bank := (home k).1

theorem slots_injective : Injective slot := by
  have h (k : Child) : slot k =
    if k=.inl .raw then .inl (.inr .count)
    else if k=.inr (.inl .src) then .inl (.inr .wide)
    else if k=StartStockLogTailTM2.inputKey then .inl (.inr .quotient) else .inr k := by
    cases k with
    | inl k => cases k <;> rfl
    | inr k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr k =>
        cases k with
        | inl k => cases k <;> rfl
        | inr k => cases k <;> rfl
  intro x y hxy
  rw [h,h] at hxy
  by_cases h0 : x=.inl .raw <;> by_cases h1 : y=.inl .raw <;>
    by_cases h2 : x=.inr (.inl .src) <;> by_cases h3 : y=.inr (.inl .src) <;>
    by_cases h4 : x=StartStockLogTailTM2.inputKey <;> by_cases h5 : y=StartStockLogTailTM2.inputKey <;>
    simp_all [StartStockLogTailTM2.inputKey]

def childLayout : Layout StartStockLogTailTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def machine : Phase → Stmt
  | .prev q => relocate prevLayout Phase.prev (fun _ => .log .trim) (StartStockQuotientTM2.machine q)
  | .log q => relocate childLayout Phase.log (fun _ => .done) (StartStockLogTailTM2.machine q)
  | .done => .halt

def input (n : List Unit) (t cap : List Bool) (v : Register) : Cfg :=
  ⟨some (.prev (.reserve .ready)),v,fun
    | .inl k => (StartStockQuotientTM2.initial n t cap v).stk k
    | .inr _ => []⟩

def countOut (s : Stacks) (a : Bool) : List Bool :=
  StartStockLogTailTM2.countOut (fun k => s (.inr k)) a

def levelKey : Prev := .inl (.inl RecipeReserveDescentTM2.levelKey)
def capKey : Prev := .inr .cap
def templateKey : Prev := .inl (.inl RecipeReserveDescentTM2.templateKey)
def stockKey : Prev := .inr .wide
def zeroKey : Bank := .inr (.inl .zero2)

theorem stack_calls (q : Phase) : stackCalls (machine q)≤2 := by
  cases q with
  | prev q => rw [machine,relocate_calls]; exact (StartStockQuotientTM2.stack_calls q).trans (by decide)
  | log q => rw [machine,relocate_calls]; exact StartStockLogTailTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem prevView (s : Stacks) (k : Prev) : project prevLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem child_prepared (s : Stacks) (stock q : List Bool) (width : List Unit)
    (hW : s (.inl (.inr .count))=width) (hS : s (.inl stockKey)=stock)
    (hQ : s (.inl (.inr .quotient))=q) (hf : ∀ k,s (.inr k)=[]) :
    project childLayout s=StartStockLogTailTM2.inputBanks stock q width := by
  funext k
  cases k with
  | inl k =>
    cases k with
    | raw => change List.map id (s (.inl (.inr .count)))=width; rw [List.map_id_fun]; exact hW
    | _ => change List.map id (s (.inr _))=[]; rw [hf]; rfl
  | inr k =>
    cases k with
    | inl k =>
      cases k with
      | src => change List.map id (s (.inl stockKey))=stock; rw [List.map_id_fun];exact hS
      | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
    | inr k =>
      cases k with
      | inl k =>
        cases k with
        | a0 => change List.map id (s (.inl (.inr .quotient)))=q;rw [List.map_id_fun];exact hQ
        | _ => change List.map id (s (.inr _))=[];rw [hf];rfl
      | inr k =>
        cases k with
        | inl k =>
          cases k with
          | todo => change List.map id (s (.inr _))=[];rw [hf];rfl
          | cap k => cases k <;> (change List.map id (s (.inr _))=[];rw [hf];rfl)
        | inr k => cases k; change List.map id (s (.inr _))=[];rw [hf];rfl

def price (w n : ℕ) := StartStockQuotientTM2.price w n+StartStockLogTailTM2.price w+1

theorem encoded_log {w : ℕ} (n R : ℕ) (t : List Bool) (ht : t.length=w) (h2 : 2<2^w)
    (hR : R<2^w) (hn : stock n<2^w) (v : Register) :
    ∃ k≤price w n, ∃ s' : Stacks, ∃ a,
      Ticks (TM2.step machine) k (input (List.replicate n ()) t (bits w R) v) ⟨none,some a,s'⟩ ∧
      countOut s' a=bits w (Nat.log 2 (R/stock n)) ∧
      s' (.inl levelKey)=List.replicate n () ∧ s' (.inl templateKey)=t ∧
      s' (.inl capKey)=bits w R ∧ s' zeroKey=bits w 0 := by
  let u := List.replicate n ()
  let cap := bits w R
  let stock := bits (w+1) (stock n)
  let q := bits w (R/Patience.Orders.stock n)
  let width := List.replicate (w+1) ()
  let ini := input u t cap v
  obtain ⟨i,hi,z,hI⟩ := StartStockQuotientTM2.encoded_quotient n R t ht hR hn v
  have h0 : Related prevLayout Phase.prev (fun _ => .log .trim)
      (StartStockQuotientTM2.initial u t cap v) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [prevView];rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next prevLayout Phase.prev (fun _ => .log .trim)
    StartStockQuotientTM2.machine machine (fun _ => rfl) hI h0
  have hf (k : Child) : s (.inr k)=[] := hF _ (by intro l eq;cases eq)
  have hw : s (.inl (.inr .count))=width := by have e := congrFun hP (.inr .count); rwa [prevView] at e
  have hd : s (.inl stockKey)=stock := by have e := congrFun hP stockKey; rwa [prevView] at e
  have hq : s (.inl (.inr .quotient))=q := by have e := congrFun hP (.inr .quotient); rwa [prevView] at e
  have h1 : Related childLayout Phase.log (fun _ => .done)
      (StartStockLogTailTM2.initial stock q width z) (⟨some (.log .trim),z,s⟩ : Cfg) :=
    ⟨rfl,rfl,child_prepared s stock q width hw hd hq hf⟩
  have hx : R/Patience.Orders.stock n<2^w := (Nat.div_le_self _ _).trans_lt hR
  obtain ⟨j,hj,p,a,hJ,hCount,_,hZ,_⟩ := StartStockLogTailTM2.encoded_log_tail
    (d := Patience.Orders.stock n) h2 hx z
  obtain ⟨f,hT,hQ,hG⟩ := halt_to_next childLayout Phase.log (fun _ => .done)
    StartStockLogTailTM2.machine machine (fun _ => rfl) hJ h1
  have hCount' : countOut f a=bits w (Nat.log 2 (R/Patience.Orders.stock n)) := by
    cases a with
    | false =>
      have e := congrFun hQ (.inl .zero1)
      change List.map id (f (.inr (.inl .zero1)))=StartStockLogTailTM2.countOut p false at e
      rw [List.map_id_fun] at e
      exact e.trans hCount
    | true =>
      have e := congrFun hQ (.inr (.inr (.inr (.inl (.cap .out)))))
      change List.map id (f (.inr (.inr (.inr (.inr (.inl (.cap .out)))))))=
        StartStockLogTailTM2.countOut p true at e
      rw [List.map_id_fun] at e
      exact e.trans hCount
  have hLevel : f (.inl levelKey)=u := by
    have e := congrFun hP levelKey
    rw [prevView] at e
    exact (hG _ (by
      rintro (k|k)
      · cases k <;> intro eq <;> cases eq
      · cases k with
        | inl k => cases k <;> intro eq <;> cases eq
        | inr k => cases k with | inl k => cases k <;> intro eq <;> cases eq | inr k => cases k <;> intro eq <;> cases eq)).trans e
  have hTemp : f (.inl templateKey)=t := by
    have e := congrFun hP templateKey
    rw [prevView] at e
    exact (hG _ (by
      rintro (k|k)
      · cases k <;> intro eq <;> cases eq
      · cases k with
        | inl k => cases k <;> intro eq <;> cases eq
        | inr k => cases k with | inl k => cases k <;> intro eq <;> cases eq | inr k => cases k <;> intro eq <;> cases eq)).trans e
  have hCap : f (.inl capKey)=cap := by
    have e := congrFun hP capKey
    rw [prevView] at e
    exact (hG _ (by
      rintro (k|k)
      · cases k <;> intro eq <;> cases eq
      · cases k with
        | inl k => cases k <;> intro eq <;> cases eq
        | inr k => cases k with | inl k => cases k <;> intro eq <;> cases eq | inr k => cases k <;> intro eq <;> cases eq)).trans e
  have hz : f zeroKey=bits w 0 := by
    have e := congrFun hQ (.inl .zero2)
    change List.map id (f zeroKey)=p (.inl .zero2) at e
    rw [List.map_id_fun] at e
    exact e.trans hZ
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,some a,f⟩ ⟨none,some a,f⟩ := ticks_one rfl
  have hU := ticks_join hS hT
  exact ⟨i+j+1,Nat.add_le_add_right (Nat.add_le_add hi hj) 1,f,a,ticks_join hU stop,hCount',hLevel,hTemp,hCap,hz⟩

end Patience.Orders.Query.StartStockLogTM2
