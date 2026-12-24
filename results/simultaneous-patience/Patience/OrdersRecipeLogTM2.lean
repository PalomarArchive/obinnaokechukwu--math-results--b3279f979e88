module
public import Patience.OrdersRecipeLogReadTM2
public import Patience.OrdersRecipeLogIncrementTM2

/-! # Original source repeated division logarithm in finite stack control
Real quotient/zero flag drives the original early branch. True count and
dividend bank owners move separately by single bits, written on halt. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLogTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Bank := RecipeLogReadTM2.Bank ⊕ (RecipeUnaryValueTM2.Bank ⊕ Unit)
abbrev Alphabet : Bank → Type
  | .inl b => RecipeLogReadTM2.Alphabet b
  | .inr (.inl b) => RecipeUnaryValueTM2.Alphabet b
  | .inr (.inr _) => Bool

abbrev Register := RecipeLogReadTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | read (a c : Bool) (p : RecipeLogReadTM2.Phase)
  | choose (a c : Bool)
  | count (a c : Bool) (p : RecipeUnaryValueTM2.Phase)
  | done (a c : Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def readLayout : Layout RecipeLogReadTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def countLayout : Layout RecipeUnaryValueTM2.Alphabet Alphabet :=
  ⟨⟨fun k => .inr (.inl k),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩,fun _ => Equiv.refl _⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def choose (a c : Bool) : Register → Phase
  | none => .done a c
  | some true => .done (!a) c
  | some false => .count (!a) c (.inc c (.lit (.take (.literal 1))))

def machine : Phase → Stmt
  | .read a c q => relocate readLayout (Phase.read a c) (fun _ => .choose a c) (RecipeLogReadTM2.machine q)
  | .choose a c => .branch (fun v => v == some false)
      (.load (fun _ => none) (jump (choose a c (some false)))) (.goto (choose a c))
  | .count a c q => relocate countLayout (Phase.count a c)
      (fun _ => .read a (!c) (.begin a)) (RecipeLogIncrementTM2.machine q)
  | .done a c => .push (.inr (.inr ())) (fun _ => c) (.push (.inr (.inr ())) (fun _ => a) .halt)

def owned (read : ∀ k, List (RecipeLogReadTM2.Alphabet k))
    (count : ∀ k, List (RecipeUnaryValueTM2.Alphabet k)) (tag : List Bool) : Stacks
  | .inl k => read k
  | .inr (.inl k) => count k
  | .inr (.inr _) => tag

def state (a c : Bool) (u : List Unit) (d z x count tag : List Bool) : Stacks :=
  owned (RecipeLogReadTM2.owned a u d z x [] [] []) (RecipeUnaryValueTM2.owned c [] count [] []) tag

def cfg (p : Phase) (r : Register) (s : Stacks) : Cfg := ⟨some p,r,s⟩

def ready (a c : Bool) (u : List Unit) (d z x count : List Bool) (r : Register) : Cfg :=
  cfg (.read a c (.begin a)) r (state a c u d z x count [])

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | read a c p => rw [machine,relocate_calls]; exact (RecipeLogReadTM2.stack_calls p).trans (by decide)
  | count a c p => rw [machine,relocate_calls]; exact (RecipeLogIncrementTM2.stack_calls p).trans (by decide)
  | choose => exact Nat.zero_le _
  | done => exact le_rfl

private theorem readView (s : Stacks) (k : RecipeLogReadTM2.Bank) :
    project readLayout s k=s (.inl k) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem countView (s : Stacks) (k : RecipeUnaryValueTM2.Bank) :
    project countLayout s k=s (.inr (.inl k)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem restore_read {s : Stacks} {rd : ∀ k, List (RecipeLogReadTM2.Alphabet k)}
    {co : ∀ k, List (RecipeUnaryValueTM2.Alphabet k)}
    (hp : project readLayout s=rd) (hf : ∀ j, (∀ k, j≠readLayout.slot k)→s j=owned rd co [] j) :
    s=owned rd co [] := by
  funext j
  cases j with
  | inl j => have e := congrFun hp j; rw [readView] at e; exact e
  | inr j => apply hf; intro k e; cases e

private theorem restore_count {s : Stacks} {rd : ∀ k, List (RecipeLogReadTM2.Alphabet k)}
    {co : ∀ k, List (RecipeUnaryValueTM2.Alphabet k)}
    (hp : project countLayout s=co) (hf : ∀ j, (∀ k, j≠countLayout.slot k)→s j=owned rd co [] j) :
    s=owned rd co [] := by
  funext j
  cases j with
  | inl j => apply hf; intro k e; cases e
  | inr j =>
    cases j with
    | inl k => have e := congrFun hp k; rw [countView] at e; exact e
    | inr k => apply hf; intro k e; cases e

private theorem tag_done (a c : Bool) (u : List Unit) (d z x count : List Bool) (r : Register) :
    Ticks (TM2.step machine) 1 (cfg (.done a c) r (state a c u d z x count []))
      ⟨none,r,state a c u d z x count [a,c]⟩ := by
  apply ticks_one
  simp only [cfg,machine,TM2.step,TM2.stepAux,Option.some.injEq]
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k =>
    cases k with
    | inl k => rfl
    | inr k => cases k; rfl

private theorem read_empty (a : Bool) (d z x : List Bool) (r : Register) :
    Ticks (TM2.step RecipeLogReadTM2.machine) 2
      (RecipeLogReadTM2.cfg (.begin a) r (RecipeLogReadTM2.owned a [] d z x [] [] []))
      ⟨none,none,RecipeLogReadTM2.owned a [] d z x [] [] []⟩ := by
  let s := RecipeLogReadTM2.owned a [] d z x [] [] []
  refine .cons (b := RecipeLogReadTM2.cfg .done none s) ?_ (ticks_one rfl)
  simp only [RecipeLogReadTM2.cfg,RecipeLogReadTM2.machine,TM2.step,TM2.stepAux,Option.some.injEq,
    RecipeLogReadTM2.jump]
  change (⟨some RecipeLogReadTM2.Phase.done,none,update s RecipeLogReadTM2.Bank.todo []⟩ :
    RecipeLogReadTM2.Cfg)=⟨some .done,none,s⟩
  rw [show ([] : List Unit)=s .todo from rfl,update_eq_self]

theorem empty_todo (a c : Bool) (d z x count : List Bool) (r : Register) :
    Ticks (TM2.step machine) 4 (ready a c [] d z x count r)
      ⟨none,none,state a c [] d z x count [a,c]⟩ := by
  let s := state a c [] d z x count []
  have h0 : Related readLayout (Phase.read a c) (fun _ => .choose a c)
      (RecipeLogReadTM2.cfg (.begin a) r (RecipeLogReadTM2.owned a [] d z x [] [] []))
      (ready a c [] d z x count r) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [readView]
    rfl
  obtain ⟨t,hT,hP,hF⟩ := halt_to_next readLayout (Phase.read a c) (fun _ => .choose a c)
    RecipeLogReadTM2.machine machine (fun _ => rfl) (read_empty a d z x r) h0
  have ht : t=s := restore_read hP hF
  rw [ht] at hT
  have hc : Ticks (TM2.step machine) 1 ⟨some (.choose a c),none,s⟩ (cfg (.done a c) none s) :=
    ticks_one rfl
  exact ticks_join (ticks_join hT hc) (tag_done a c [] d z x count none)

private theorem swap_frame (a : Bool) (u : List Unit) (d z q : List Bool) :
    RecipeLogReadTM2.owned a u d z [] q [] []=
      RecipeLogReadTM2.owned (!a) u d z q [] [] [] := by
  funext k
  cases a <;> cases k <;> rfl

theorem one_read {w b x : ℕ} (hb : 2≤b) (hf : b<2^w) (hx : x<2^w) (a c : Bool)
    (u : List Unit) (count : List Bool) (r : Register) :
    let d := bits (w+1) b
    let z := bits w 0
    ∃ k≤22*w^2+57*w+21, Ticks (TM2.step machine) k (ready a c (()::u) d z (bits w x) count r)
      (cfg (.choose a c) (some (decide (x/b=0))) (state (!a) c u d z (bits w (x/b)) count [])) := by
  intro d z
  let old := bits w x
  let q := bits w (x/b)
  obtain ⟨k,hk,hK⟩ := RecipeLogReadTM2.quotient_and_test hb hf hx a u r
  have h0 : Related readLayout (Phase.read a c) (fun _ => .choose a c)
      (RecipeLogReadTM2.cfg (.begin a) r (RecipeLogReadTM2.owned a (()::u) d z old [] [] []))
      (ready a c (()::u) d z old count r) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [readView]
    rfl
  obtain ⟨t,hT,hP,hF⟩ := halt_to_next readLayout (Phase.read a c) (fun _ => .choose a c)
    RecipeLogReadTM2.machine machine (fun _ => rfl) hK h0
  have ht : t=state (!a) c u d z q count [] := by
    unfold state
    rw [←swap_frame a u d z q]
    apply restore_read hP
    intro j hj
    cases j with
    | inl j => exact False.elim (hj j rfl)
    | inr j => cases j <;> exact hF _ hj
  rw [ht] at hT
  exact ⟨k,hk,hT⟩

theorem one_count {w y : ℕ} (hy : y+1<2^w) (a c : Bool)
    (u : List Unit) (d z q : List Bool) :
    ∃ k≤28*w+18, Ticks (TM2.step machine) k
      (cfg (.choose a c) (some false) (state (!a) c u d z q (bits w y) []))
      (ready (!a) (!c) u d z q (bits w (y+1)) (some (!c))) := by
  let st := state (!a) c u d z q (bits w y) []
  let p := RecipeUnaryValueTM2.Phase.inc c (.lit (.take (.literal 1)))
  let d0 := cfg (.count (!a) c p) none st
  have step0 : Ticks (TM2.step machine) 1 (cfg (.choose a c) (some false) st) d0 := ticks_one rfl
  obtain ⟨k,hk,hK⟩ := RecipeLogIncrementTM2.encoded_count hy c
  have h0 : Related countLayout (Phase.count (!a) c) (fun _ => .read (!a) (!c) (.begin (!a)))
      (RecipeLogIncrementTM2.initial c (bits w y)) d0 := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [countView]
    rfl
  obtain ⟨t,hT,hP,hF⟩ := halt_to_next countLayout (Phase.count (!a) c)
    (fun _ => .read (!a) (!c) (.begin (!a))) RecipeLogIncrementTM2.machine machine (fun _ => rfl) hK h0
  have ht : t=state (!a) (!c) u d z q (bits w (y+1)) [] := by
    apply restore_count hP
    intro j hj
    cases j with
    | inl j => exact hF _ hj
    | inr j =>
      cases j with
      | inl j => exact False.elim (hj j rfl)
      | inr j => exact hF _ hj
  rw [ht] at hT
  exact ⟨1+k,by omega,ticks_join step0 hT⟩

def localPrice (w : ℕ) := 22*w^2+85*w+39

theorem encoded_log_prefix {w b s x y : ℕ} (hw : 0<w) (hb : 2≤b) (hf : b<2^w)
    (hs : s≤w) (hx : x<2^s) (hy : y+s<2^w) (a c : Bool) (r : Register) :
    ∃ k≤s*localPrice w+4, ∃ a' c' u q r',
      Ticks (TM2.step machine) k (ready a c (List.replicate s ()) (bits (w+1) b) (bits w 0)
        (bits w x) (bits w y) r)
        ⟨none,r',state a' c' u (bits (w+1) b) (bits w 0) q (bits w (y+(logRun w b s x).1)) [a',c']⟩ := by
  induction s generalizing x y a c r with
  | zero =>
    refine ⟨4,by omega,a,c,[],bits w x,none,?_⟩
    simpa only [Nat.add_zero,logRun,List.replicate_zero] using empty_todo a c (bits (w+1) b)
      (bits w 0) (bits w x) (bits w y) r
  | succ s ih =>
    have hfit := hx.trans_le (Nat.pow_le_pow_right (by decide) hs)
    obtain ⟨i,hi,hI⟩ := one_read hb hf hfit a c (List.replicate s ()) (bits w y) r
    have e := RecipeLogMachine.log_source_step hw hb hf hs hx
    let q := bits w (x/b)
    let d := bits (w+1) b
    let z := bits w 0
    let u := List.replicate s ()
    by_cases hzero : x/b=0
    · simp only [hzero,decide_true] at hI
      have hC : Ticks (TM2.step machine) 1 (cfg (.choose a c) (some true) (state (!a) c u d z q (bits w y) []))
          (cfg (.done (!a) c) (some true) (state (!a) c u d z q (bits w y) [])) := ticks_one rfl
      rw [hzero] at e
      simp only [ite_true] at e
      refine ⟨i+1+1,?_,!a,c,u,q,some true,?_⟩
      · rw [Nat.succ_mul];unfold localPrice;omega
      · rw [e,Nat.add_zero]
        have hI' : Ticks (TM2.step machine) i (ready a c (()::u) d z (bits w x) (bits w y) r)
            (cfg (.choose a c) (some true) (state (!a) c u d z q (bits w y) [])) := by
          simpa only [q,hzero,d,z,u] using hI
        have hD := ticks_join hI' hC
        have hFinal := ticks_join hD (tag_done (!a) c u d z q (bits w y) (some true))
        exact hFinal
    · have hnext : x/b<2^s := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
        rw [pow_succ] at hx
        exact hx.trans_le (Nat.mul_le_mul_left _ hb)
      have hy1 : y+1<2^w := by omega
      have hy' : y+1+s<2^w := by omega
      have hI' : Ticks (TM2.step machine) i (ready a c (()::u) d z (bits w x) (bits w y) r)
          (cfg (.choose a c) (some false) (state (!a) c u d z q (bits w y) [])) := by
        simpa only [q,hzero,decide_false,d,z,u] using hI
      obtain ⟨j,hj,hJ⟩ := one_count hy1 a c u d z q
      obtain ⟨k,hk,a',c',u',q',r',hK⟩ := ih (by omega) hnext hy' (!a) (!c) (some (!c))
      have e' : y+1+(logRun w b s (x/b)).1 = y+(logRun w b (s+1) x).1 := by simp only [e,hzero,ite_false];omega
      rw [e'] at hK
      refine ⟨i+j+k,?_,a',c',u',q',r',ticks_join (ticks_join hI' hJ) hK⟩
      rw [Nat.succ_mul]
      unfold localPrice at *
      omega


def parsedLogPrice (w s : ℕ) := s*localPrice w+4

theorem encoded_logRun {w b s x : ℕ} (hw : 0<w) (hb : 2≤b) (hf : b<2^w)
    (hs : s≤w) (hx : x<2^s) (a c : Bool) (r : Register) :
    ∃ k≤parsedLogPrice w s, ∃ a' c' u q r',
      Ticks (TM2.step machine) k
        (ready a c (List.replicate s ()) (bits (w+1) b) (bits w 0) (bits w x) (bits w 0) r)
        ⟨none,r',state a' c' u (bits (w+1) b) (bits w 0) q (bits w (logRun w b s x).1) [a',c']⟩ := by
  have hy : 0+s<2^w := by
    simpa only [Nat.zero_add] using hs.trans_lt (Nat.lt_pow_self (by decide : 1<2))
  simpa only [Nat.zero_add,parsedLogPrice] using encoded_log_prefix hw hb hf hs hx hy a c r

def readCode : RecipeLogReadTM2.Phase →
    Fin 7 × Bool × (Option SqrtSquareWireTM2.Phase × Option DivisionTM2.Phase × Option PreservedCompareTM2.Phase)
  | .begin b => (0,b,none,none,none)
  | .wire b q => (1,b,some q,none,none)
  | .div b q => (2,b,none,some q,none)
  | .old b => (3,b,none,none,none)
  | .rem b => (4,b,none,none,none)
  | .compare b q => (5,b,none,none,some q)
  | .done => (6,false,none,none,none)

instance readFinite : Finite RecipeLogReadTM2.Phase := Finite.of_injective readCode
  (by intro a b h; cases a <;> cases b <;> simp_all [readCode,Prod.ext_iff])

def phaseCode : Phase → Fin 4 × Bool × Bool × (Option RecipeLogReadTM2.Phase × Option RecipeUnaryValueTM2.Phase)
  | .read a c p => (0,a,c,some p,none)
  | .choose a c => (1,a,c,none,none)
  | .count a c p => (2,a,c,none,some p)
  | .done a c => (3,a,c,none,none)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => RecipeLogReadTM2.bankSymbols k
  | .inr (.inl k) => RecipeUnaryValueTM2.bankSymbols k
  | .inr (.inr _) => inferInstanceAs (Fintype Bool)

end Patience.Orders.Query.RecipeLogTM2
