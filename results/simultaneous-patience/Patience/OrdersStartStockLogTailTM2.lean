module
public import Patience.OrdersRecipeLogTM2
public import Patience.OrdersRecipeZeroSeedsTM2
public import Patience.OrdersRecipeStartStockLog

/-! # Original startStock base-two logarithm after the actual quotient
Pay one pop of the real wide-width token, emit literal two from the
stored widened stock, generate three real zero words, and run exact
standard source logarithm. Physically read and consume both owner tags. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockLogTailTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Zero := RecipeZeroSeedsTM2.Bank
abbrev Lit := SpanWordTransformTM2.Bank
abbrev Log := RecipeLogTM2.Bank
abbrev Bank := Zero ⊕ (Lit ⊕ Log)
abbrev Alphabet : Bank → Type
  | .inl k => RecipeZeroSeedsTM2.Alphabet k
  | .inr (.inl k) => SpanWordTransformTM2.Alphabet k
  | .inr (.inr k) => RecipeLogTM2.Alphabet k

abbrev Register := RecipeLogTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

inductive Phase
  | trim | lit (q : SpanWordTransformTM2.Phase)
  | zeros (q : RecipeZeroSeedsTM2.Phase)
  | log (q : RecipeLogTM2.Phase)
  | readDividend | readCount | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def zeroLayout : Layout RecipeZeroSeedsTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨fun k => .inr (.inl k),fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩,
    fun _ => Equiv.refl _⟩

def home (k : Log) : Σ j : Bank, RecipeLogTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .todo => ⟨.inl .width,Equiv.refl Unit⟩
  | .inl .divisor => ⟨.inr (.inl .out),Equiv.refl Bool⟩
  | .inl .zero => ⟨.inl .zero0,Equiv.refl Bool⟩
  | .inr (.inl (.cap .source)) => ⟨.inl .zero1,Equiv.refl Bool⟩
  | k => ⟨.inr (.inr k),Equiv.refl _⟩

def slot (k : Log) : Bank := (home k).1

theorem slots_injective : Injective slot := by
  rintro (k|k) (j|j) h
  · cases k <;> cases j <;> simp_all [slot,home]
  · cases j with
    | inr j => cases j; cases k <;> simp_all [slot,home]
    | inl j =>
      cases j with
      | todo => cases k <;> simp_all [slot,home]
      | cap j => cases k <;> cases j <;> simp_all [slot,home]
  · cases k with
    | inr k => cases j <;> cases k <;> simp_all [slot,home]
    | inl k =>
      cases k with
      | todo => cases j <;> simp_all [slot,home]
      | cap k => cases j <;> cases k <;> simp_all [slot,home]
  · cases k with
    | inr k =>
      cases j with
      | inl j => cases j with | todo => simp_all [slot,home] | cap j => cases j <;> simp_all [slot,home]
      | inr j => cases k; cases j; simp_all [slot,home]
    | inl k =>
      cases k with
      | todo =>
        cases j with
        | inl j => cases j with | todo => rfl | cap j => cases j <;> simp_all [slot,home]
        | inr j => cases j; simp_all [slot,home]
      | cap k =>
        cases j with
        | inl j => cases j with | todo => cases k <;> simp_all [slot,home] | cap j => cases j <;> cases k <;> simp_all [slot,home]
        | inr j => cases j; cases k <;> simp_all [slot,home]

def logLayout : Layout RecipeLogTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def inputKey : Bank := .inr (.inr (.inl .a0))
def tagKey : Bank := .inr (.inr (.inr (.inr ())))

def machine : Phase → Stmt
  | .trim => .pop (.inl .raw) (fun v _ => v) (.goto (fun _ => .lit (.take (.literal 2))))
  | .lit q => relocate litLayout Phase.lit (fun _ => .zeros .read) (SpanWordTransformTM2.machine q)
  | .zeros q => relocate zeroLayout Phase.zeros (fun _ => .log (.read false false (.begin false)))
      (RecipeZeroSeedsTM2.machine q)
  | .log q => relocate logLayout Phase.log (fun _ => .readDividend) (RecipeLogTM2.machine q)
  | .readDividend => .pop tagKey (fun _ x => x) (.goto (fun _ => .readCount))
  | .readCount => .pop tagKey (fun _ x => x) (.goto (fun r => .done (r.getD false)))
  | .done a => .load (fun _ => some a) .halt

def inputBanks (stock q : List Bool) (u : List Unit) : Stacks
  | .inl .raw => u
  | .inr (.inl .src) => stock
  | .inr (.inr (.inl .a0)) => q
  | _ => []

def initial (stock q : List Bool) (u : List Unit) (v : Register) : Cfg :=
  ⟨some .trim,v,inputBanks stock q u⟩

def countOut (s : Stacks) (a : Bool) : List Bool :=
  if a then s (.inr (.inr (.inr (.inl (.cap .out))))) else s (.inl .zero1)

def price (w : ℕ) := RecipeLogTM2.parsedLogPrice w w+12*w+17

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | lit q => rw [machine,relocate_calls];exact (SpanWordTransformTM2.stack_calls q).trans (by decide)
  | zeros q => rw [machine,relocate_calls];exact (RecipeZeroSeedsTM2.stack_calls q).trans (by decide)
  | log q => rw [machine,relocate_calls];exact RecipeLogTM2.stack_calls q
  | trim | readDividend | readCount => exact (by decide : 1≤2)
  | done => exact Nat.zero_le _

private theorem zeroView (s : Stacks) (k : Zero) : project zeroLayout s k=s (.inl k) := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem litView (s : Stacks) (k : Lit) : project litLayout s k=s (.inr (.inl k)) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem encoded_log_tail {w x d : ℕ} (h2 : 2<2^w) (hx : x<2^w) (v : Register) :
    ∃ n≤price w, ∃ s' : Stacks, ∃ a,
      Ticks (TM2.step machine) n (initial (bits (w+1) d) (bits w x) (List.replicate (w+1) ()) v)
        ⟨none,some a,s'⟩ ∧
      countOut s' a=bits w (Nat.log 2 x) ∧ s' (.inr (.inl .src))=bits (w+1) d ∧
      s' (.inl .zero2)=bits w 0 ∧ s' tagKey=[] := by
  let stock := bits (w+1) d
  let q := bits w x
  let u := List.replicate w ()
  let div := bits (w+1) 2
  let z := bits w 0
  let ini := initial stock q (()::u) v
  let f : Cfg := ⟨some (.lit (.take (.literal 2))),v,inputBanks stock q u⟩
  have trim : Ticks (TM2.step machine) 1 ini f := by
    apply ticks_one
    simp only [ini,initial,f,TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with
    | inl k => cases k <;> rfl
    | inr k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k with
        | inl k => cases k <;> rfl
        | inr k => rfl
  have h0 : Related litLayout Phase.lit (fun _ => .zeros .read)
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 2) stock) v) f := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [litView];cases k <;> rfl
  obtain ⟨i,hi,b,hI⟩ := SpanWordTransformTM2.encoded_literal 2 stock v
  rw [show stock.length=w+1 from bits_length _ _] at hi hI
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next litLayout Phase.lit (fun _ => .zeros .read)
    SpanWordTransformTM2.machine machine (fun _ => rfl) hI h0
  have hStock : s (.inr (.inl .src))=stock := by have e := congrFun hP SpanWordTransformTM2.Bank.src; rwa [litView] at e
  have hDiv : s (.inr (.inl .out))=div := by have e := congrFun hP SpanWordTransformTM2.Bank.out; rwa [litView] at e
  have hOther₀ (k : Zero) : s (.inl k)=f.stk (.inl k) :=
    hF _ (by intro k en;cases en)
  have hOther₁ (k : Log) : s (.inr (.inr k))=f.stk (.inr (.inr k)) :=
    hF _ (by intro k en;cases en)
  have h1 : Related zeroLayout Phase.zeros (fun _ => .log (.read false false (.begin false)))
      (RecipeZeroSeedsTM2.active (RecipeZeroSeedsMachine.start u) b)
      (⟨some (.zeros .read),b,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [zeroView];cases k <;> exact hOther₀ _
  obtain ⟨j,hj,c,hJ⟩ := RecipeZeroSeedsTM2.encoded_zero_seeds w b
  obtain ⟨g,hG,hQ,hN⟩ := halt_to_next zeroLayout Phase.zeros (fun _ => .log (.read false false (.begin false)))
    RecipeZeroSeedsTM2.machine machine (fun _ => rfl) hJ h1
  have hZ (k : Zero) : g (.inl k)=RecipeZeroSeedsTM2.bank ⟨.done,[],u,z,z,z⟩ k := by
    have e := congrFun hQ k
    rw [zeroView] at e
    simpa only [z,DivisionMachine.bits_zero] using e
  have hFrame (k : Lit ⊕ Log) : g (.inr k)=s (.inr k) := hN _ (by intro j en;cases en)
  have hw : 0<w := by
    by_contra he
    have h : w=0 := by omega
    subst w
    exact (by decide : ¬2<2^0) h2
  obtain ⟨k,hk,a',c',u',q',r',hK⟩ :=
    RecipeLogTM2.encoded_logRun hw (by decide : 2≤2) h2 le_rfl hx false false c
  have h2' : Related logLayout Phase.log (fun _ => .readDividend)
      (RecipeLogTM2.ready false false u div z q z c)
      (⟨some (.log (.read false false (.begin false))),c,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k =>
      cases k with
      | todo => change List.map id (g (.inl .width))=u;rw [List.map_id_fun];exact hZ _
      | divisor => change List.map id (g (.inr (.inl .out)))=div;rw [List.map_id_fun];exact (hFrame _).trans hDiv
      | zero => change List.map id (g (.inl .zero0))=z;rw [List.map_id_fun];exact hZ _
      | a0 => change List.map id (g inputKey)=q;rw [List.map_id_fun];exact (hFrame _).trans (hOther₁ _)
      | _ =>
        change List.map id (g (.inr (.inr _)))=[]
        rw [List.map_id_fun]
        exact (hFrame _).trans (hOther₁ _)
    | inr k =>
      cases k with
      | inl k =>
        cases k with
        | todo =>
          change List.map id (g (.inr (.inr _)))=[]
          rw [List.map_id_fun];exact (hFrame _).trans (hOther₁ _)
        | cap k =>
          cases k with
          | source => change List.map id (g (.inl .zero1))=z;rw [List.map_id_fun];exact hZ _
          | _ =>
            change List.map id (g (.inr (.inr _)))=[]
            rw [List.map_id_fun];exact (hFrame _).trans (hOther₁ _)
      | inr k =>
        cases k
        change List.map id (g tagKey)=[]
        rw [List.map_id_fun];exact (hFrame _).trans (hOther₁ _)
  obtain ⟨m,hM,hE,hA⟩ := halt_to_next logLayout Phase.log (fun _ => .readDividend)
    RecipeLogTM2.machine machine (fun _ => rfl) hK h2'
  have hTag : m tagKey=[a',c'] := by
    have e := congrFun hE (.inr (.inr ()))
    change List.map id (m tagKey)=[a',c'] at e
    rwa [List.map_id_fun] at e
  let m₁ := update m tagKey ([c'] : List Bool)
  let out := update m tagKey ([] : List Bool)
  have s₁ : TM2.step machine ⟨some .readDividend,r',m⟩=some ⟨some .readCount,some a',m₁⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,hTag];rfl
  have s₂ : TM2.step machine ⟨some .readCount,some a',m₁⟩=some ⟨some (.done c'),some c',out⟩ := by
    have h : m₁ tagKey=[c'] := Function.update_self _ _ _
    simp only [TM2.step,machine,TM2.stepAux,h]
    change some (⟨some (.done c'),some c',update m₁ tagKey []⟩ : Cfg)=_
    change some (⟨some (.done c'),some c',update (update m tagKey [c']) tagKey []⟩ : Cfg)=
      some (⟨some (.done c'),some c',update m tagKey []⟩ : Cfg)
    have hEq : update (update m tagKey [c']) tagKey ([] : List Bool)=update m tagKey [] :=
      Function.update_idem _ _ _
    exact congrArg (fun f : Stacks => some (⟨some (.done c'),some c',f⟩ : Cfg)) hEq
  have finish : Ticks (TM2.step machine) 3 ⟨some .readDividend,r',m⟩
      ⟨none,some c',out⟩ := .cons s₁ (.cons s₂ (ticks_one rfl))
  have unchanged (k : Bank) (h : k≠tagKey) : out k=m k := Function.update_of_ne h ([] : List Bool) m
  have hCount : countOut out c'=bits w (Nat.log 2 x) := by
    have hs := (logRun_spec w 2 w x hw (by decide) h2 le_rfl hx).1
    cases c'
    · have e := congrFun hE (.inr (.inl (.cap .source)))
      change List.map id (m (.inl .zero1))=bits w (logRun w 2 w x).1 at e
      rw [List.map_id_fun,hs] at e
      exact (unchanged (Sum.inl RecipeZeroSeedsTM2.Bank.zero1 : Bank) (by decide)).trans e
    · have e := congrFun hE (.inr (.inl (.cap .out)))
      change List.map id (m (.inr (.inr (.inr (.inl (.cap .out))))))=bits w (logRun w 2 w x).1 at e
      rw [List.map_id_fun,hs] at e
      exact (unchanged (Sum.inr (.inr (.inr (.inl (.cap .out)))) : Bank) (by decide)).trans e
  have hS' : out (.inr (.inl .src))=stock := by
    have he := hA (.inr (.inl .src)) (by
      rintro (j|j)
      · cases j <;> intro eq <;> cases eq
      · cases j with
        | inl j => cases j with
          | todo => intro eq; cases eq
          | cap j => cases j <;> intro eq <;> cases eq
        | inr j => cases j; intro eq; cases eq)
    exact (unchanged (Sum.inr (.inl SpanWordTransformTM2.Bank.src) : Bank) (by decide)).trans
      (he.trans ((hFrame _).trans hStock))
  have hZ' : out (.inl .zero2)=z := by
    have he := hA (.inl .zero2) (by
      rintro (j|j)
      · cases j <;> intro eq <;> cases eq
      · cases j with
        | inl j => cases j with | todo => decide | cap j => cases j <;> decide
        | inr j => cases j;decide)
    exact (unchanged (Sum.inl RecipeZeroSeedsTM2.Bank.zero2 : Bank) (by decide)).trans
      (he.trans (hZ _))
  have hEnd : out tagKey=[] := Function.update_self _ _ _
  have hB := ticks_join trim hS
  have hC := ticks_join hB hG
  have hD := ticks_join hC hM
  refine ⟨_,?_,out,c',ticks_join hD finish,hCount,hS',hZ',hEnd⟩
  unfold price
  omega

end Patience.Orders.Query.StartStockLogTailTM2
