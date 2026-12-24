module
public import Patience.OrdersRecipeExchangePowerTM2
public import Patience.OrdersRecipeExchangeArithmetic
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersMultiplicationTM2

/-! # Literal source exchange arithmetic on stored bit words

Run both finite powers; use their actual output sides to select the
same word banks for wiring and multiplication. Neither operand
participates through an uncharged copy. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeExchangeArithmeticTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Pow := RecipeExchangePowerTM2.Bank
abbrev Mul := MultiplicationTM2.Bank
abbrev Bank := Pow ⊕ (Pow ⊕ (Bool ⊕ Mul))
abbrev Alphabet : Bank → Type
  | .inl k | .inr (.inl k) => RecipePowerTM2.Alphabet k
  | .inr (.inr _) => Bool
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
abbrev Register := RecipeExchangePowerTM2.Register

inductive Phase
  | left (e : Fin 13) (q : RecipeExchangePowerTM2.Phase)
  | right (a : Bool) (q : RecipeExchangePowerTM2.Phase)
  | wire (a b : Bool) (q : SqrtSquareWireTM2.Phase)
  | mul (a b : Bool) (q : MultiplicationTM2.Phase)
  | done (a b : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev lp (k : Pow) : Bank := .inl k
abbrev rp (k : Pow) : Bank := .inr (.inl k)
abbrev wk (b : Bool) : Bank := .inr (.inr (.inl b))
abbrev mk (k : Mul) : Bank := .inr (.inr (.inr k))
abbrev powKey (a : Bool) : Pow := if a then .inl .a1 else .inl .a0

def leftLayout : Layout RecipePowerTM2.Alphabet Alphabet :=
  ⟨⟨lp,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def rightLayout : Layout RecipePowerTM2.Alphabet Alphabet :=
  ⟨⟨rp,by intro k l h; exact Sum.inl_injective (Sum.inr_injective h)⟩,fun _ => Equiv.refl _⟩
def wireSlot (a : Bool) : SqrtSquareWireTM2.Bank → Bank
  | .source => lp (powKey a)
  | .saved => wk false
  | .reverse => wk true
def mulSlot (b : Bool) : Mul → Bank
  | .multiplier => wk true
  | .factor => rp (powKey b)
  | k => mk k

def wireLayout (a : Bool) : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot a,by intro k l h; cases a <;> cases k <;> cases l <;> simp_all [wireSlot,powKey]⟩,
    fun k => match k with
      | .source => by cases a <;> exact Equiv.refl Bool
      | .saved | .reverse => Equiv.refl Bool⟩

def mulLayout (b : Bool) : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot b,by intro k l h; cases b <;> cases k <;> cases l <;> simp_all [mulSlot,powKey]⟩,
    fun k => match k with
      | .factor => by cases b <;> exact Equiv.refl Bool
      | .multiplier | .accumulator | .saved | .packet | .inner _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .left e q => relocate leftLayout (Phase.left e) (fun r => .right (r.getD false) (.seed e))
      (RecipeExchangePowerTM2.machine q)
  | .right a q => relocate rightLayout (Phase.right a) (fun r => .wire a (r.getD false) .read)
      (RecipeExchangePowerTM2.machine q)
  | .wire a b q => relocate (wireLayout a) (Phase.wire a b) (fun _ => .mul a b (.initRead,.done))
      (SqrtSquareWireTM2.machine q)
  | .mul a b q => relocate (mulLayout b) (Phase.mul a b) (fun _ => .done a b) (MultiplicationTM2.machine q)
  | .done _ _ => .halt

def owned (l r : RecipePowerTM2.Stacks) (out : List Bool) : Stacks
  | .inl k => l k
  | .inr (.inl k) => r k
  | .inr (.inr (.inr .accumulator)) => out
  | .inr (.inr _) => []

def initial (e : Fin 13) (a b : List Bool) (v : Register) : Cfg :=
  ⟨some (.left e (.seed (RecipeExchangeArithmetic.complement e))),v,
    owned (RecipePowerTM2.stackWords false [] a []) (RecipePowerTM2.stackWords false [] b []) []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | left e q => rw [machine,relocate_calls]; exact RecipeExchangePowerTM2.stack_calls q
  | right a q => rw [machine,relocate_calls]; exact RecipeExchangePowerTM2.stack_calls q
  | wire a b q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | mul a b q => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem leftView (s : Stacks) (k : Pow) : project leftLayout s k=s (lp k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem rightView (s : Stacks) (k : Pow) : project rightLayout s k=s (rp k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private def wired (s : Stacks) (a : Bool) : SqrtSquareWireTM2.Bank → List Bool
  | .source => if a then s (lp (.inl .a1)) else s (lp (.inl .a0))
  | .saved => s (wk false)
  | .reverse => s (wk true)

private theorem wireView (s : Stacks) (a : Bool) (k : SqrtSquareWireTM2.Bank) :
    project (wireLayout a) s k=wired s a k := by
  cases a <;> cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private def multiplied (s : Stacks) (b : Bool) : Mul → List Bool
  | .multiplier => s (wk true)
  | .factor => if b then s (rp (.inl .a1)) else s (rp (.inl .a0))
  | k => s (mk k)

private theorem mulView (s : Stacks) (b : Bool) (k : Mul) :
    project (mulLayout b) s k=multiplied s b k := by
  cases b <;> cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private theorem selected (a : Bool) (base out : List Bool) :
    (if a then RecipePowerTM2.stackWords a [] base out (.inl .a1)
     else RecipePowerTM2.stackWords a [] base out (.inl .a0))=out := by
  cases a <;> rfl

def price (w : ℕ) (e : Fin 13) := RecipeExchangeArithmetic.price w e+7

theorem encoded_exchange {w a b : ℕ} (e : Fin 13)
    (ha : a<2^w) (hb : b<2^w) (ha0 : 0<a) (hb0 : 0<b)
    (h : a^(12-e.val)*b^e.val<2^w) (v : Register) :
    let A := bits w a
    let B := bits w b
    let xv := a^(12-e.val)
    let yv := b^e.val
    let x := bits w xv
    let y := bits w yv
    let s := RecipePowerLoopTM2.outputSide (12-e.val) false
    let t := RecipePowerLoopTM2.outputSide e.val false
    ∃ k≤price w e, ∃ z, Ticks (TM2.step machine) k (initial e A B v)
      ⟨none,z,owned (RecipePowerTM2.stackWords s [] A x) (RecipePowerTM2.stackWords t [] B y)
        (bits w (xv*yv))⟩ := by
  intro A B xv yv x y s t
  let left := RecipePowerTM2.stackWords s [] A x
  let right := RecipePowerTM2.stackWords t [] B y
  let c := RecipeExchangeArithmetic.complement e
  have hx : xv<2^w := (Nat.le_mul_of_pos_right xv (Nat.pow_pos hb0)).trans_lt h
  have hy : yv<2^w := (Nat.le_mul_of_pos_left yv (Nat.pow_pos ha0)).trans_lt h
  obtain ⟨i,hi,I⟩ := RecipeExchangePowerTM2.encoded_small_power c ha ha0 hx v
  have R0 : Related leftLayout (Phase.left e) (fun r => .right (r.getD false) (.seed e))
      (RecipeExchangePowerTM2.initial c A v) (initial e A B v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [leftView];rfl
  obtain ⟨f,F,FP,FF⟩ := halt_to_next leftLayout (Phase.left e) (fun r => .right (r.getD false) (.seed e))
    RecipeExchangePowerTM2.machine machine (fun _ => rfl) I R0
  have FL (k : Pow) : f (lp k)=left k := by
    have j := congrFun FP k
    rwa [leftView] at j
  have FR (k : Pow) : f (rp k)=RecipePowerTM2.stackWords false [] B [] k :=
    FF _ (by intro j eq; cases eq)
  have FS (k : Bool ⊕ Mul) : f (.inr (.inr k))=[] := by
    have j := FF (.inr (.inr k)) (by intro j eq;cases eq)
    cases k with
    | inl => exact j
    | inr k => cases k <;> exact j
  obtain ⟨j,hj,J⟩ := RecipeExchangePowerTM2.encoded_small_power e hb hb0 hy (some s)
  have R1 : Related rightLayout (Phase.right s) (fun r => .wire s (r.getD false) .read)
      (RecipeExchangePowerTM2.initial e B (some s)) (⟨some (.right s (.seed e)),some s,f⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [rightView];exact FR k
  obtain ⟨g,G,GP,GF⟩ := halt_to_next rightLayout (Phase.right s) (fun r => .wire s (r.getD false) .read)
    RecipeExchangePowerTM2.machine machine (fun _ => rfl) J R1
  have gLeft (k : Pow) : g (lp k)=left k :=
    (GF _ (by intro j eq;cases eq)).trans (FL k)
  have gRight (k : Pow) : g (rp k)=right k := by
    have j := congrFun GP k
    rwa [rightView] at j
  have gScratch (k : Bool ⊕ Mul) : g (.inr (.inr k))=[] :=
    (GF _ (by intro j eq;cases eq)).trans (FS k)
  obtain ⟨m,hm,u,M⟩ := SqrtSquareWireTM2.encoded_wire x (some t)
  have R2 : Related (wireLayout s) (Phase.wire s t) (fun _ => .mul s t (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start x) (some t))
      (⟨some (.wire s t .read),some t,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [wireView]
    cases k with
    | source =>
      change (if s then g (lp (.inl .a1)) else g (lp (.inl .a0)))=x
      rw [gLeft,gLeft]
      exact selected s A x
    | saved | reverse => exact gScratch _
  obtain ⟨q,Q,QP,QF⟩ := halt_to_next (wireLayout s) (Phase.wire s t) (fun _ => .mul s t (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) M R2
  have qRight (k : Pow) : q (rp k)=right k := by
    refine (QF _ ?_).trans (gRight k)
    intro j eq;cases s <;> cases j <;> cases eq
  have qScratch (k : Mul) : q (mk k)=[] := by
    refine (QF _ ?_).trans (gScratch _)
    intro j eq;cases s <;> cases j <;> cases eq
  obtain ⟨n,hn,z,N⟩ := MultiplicationTM2.encoded_product w xv yv hx hy h u
  have R3 : Related (mulLayout t) (Phase.mul s t) (fun _ => .done s t)
      (MultiplicationTM2.active (MultiplicationMachine.start x.reverse y) u)
      (⟨some (.mul s t (.initRead,.done)),u,q⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [mulView]
    cases k with
    | factor =>
      change (if t then q (rp (.inl .a1)) else q (rp (.inl .a0)))=y
      rw [qRight,qRight]
      exact selected t B y
    | multiplier =>
      have f := congrFun QP SqrtSquareWireTM2.Bank.reverse
      rwa [wireView] at f
    | inner k => cases k <;> exact qScratch _
    | _ => exact qScratch _
  obtain ⟨r,R,RP,RF⟩ := halt_to_next (mulLayout t) (Phase.mul s t) (fun _ => .done s t)
    MultiplicationTM2.machine machine (fun _ => rfl) N R3
  have result : r=owned left right (bits w (xv*yv)) := by
    funext k
    rcases k with (k|(k|(k|k)))
    · refine (RF _ (by intro j eq;cases t <;> cases j <;> cases eq)).trans ?_
      by_cases ht : k=powKey s
      · subst k
        have f := congrFun QP SqrtSquareWireTM2.Bank.source
        rw [wireView] at f
        cases hs : s <;> simp [hs,powKey,wired,left] at f ⊢ <;> exact f
      · refine (QF _ ?_).trans (gLeft k)
        intro j eq
        cases j with
        | source => exact ht (Sum.inl_injective eq)
        | saved | reverse => cases eq
    · by_cases ht : k=powKey t
      · subst k
        have f := congrFun RP MultiplicationTM2.Bank.factor
        rw [mulView] at f
        cases hs : t <;> simp [hs,powKey,multiplied,owned,right,RecipePowerTM2.stackWords,RecipePowerLoopTM2.owned] at f ⊢ <;> exact f
      · refine (RF _ ?_).trans (qRight k)
        intro j eq
        cases j with
        | factor => exact ht (Sum.inl_injective (Sum.inr_injective eq))
        | _ => cases eq
    · cases k
      · have f := congrFun QP SqrtSquareWireTM2.Bank.saved
        rw [wireView] at f
        exact (RF _ (by intro j eq;cases j <;> cases eq)).trans f
      · have f := congrFun RP MultiplicationTM2.Bank.multiplier
        rwa [mulView] at f
    · cases k with
      | multiplier | factor =>
        exact (RF _ (by intro j eq;cases t <;> cases j <;> cases eq)).trans (qScratch _)
      | inner j =>
        have f := congrFun RP (MultiplicationTM2.Bank.inner j)
        rw [mulView] at f
        cases j <;> exact f
      | accumulator =>
        have f := congrFun RP MultiplicationTM2.Bank.accumulator
        rwa [mulView] at f
      | saved =>
        have f := congrFun RP MultiplicationTM2.Bank.saved
        rwa [mulView] at f
      | packet =>
        have f := congrFun RP MultiplicationTM2.Bank.packet
        rwa [mulView] at f
  rw [result] at R
  have stop : Ticks (TM2.step machine) 1
      ⟨some (.done s t),z,owned left right (bits w (xv*yv))⟩
      ⟨none,z,owned left right (bits w (xv*yv))⟩ :=
    ticks_one rfl
  have path := ticks_join (ticks_join (ticks_join F G) Q) R
  refine ⟨_,?_,z,ticks_join path stop⟩
  unfold price RecipeExchangeArithmetic.price
  change i≤RecipeExchangePowerTM2.price w (RecipeExchangeArithmetic.complement e) at hi
  unfold RecipeExchangePowerTM2.price at hi hj
  simp only [x,bits_length] at hm
  omega

end Patience.Orders.Query.RecipeExchangeArithmeticTM2
