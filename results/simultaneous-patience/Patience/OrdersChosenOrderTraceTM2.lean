module
public import Patience.OrdersRecipeGreedyTraceBound
public import Patience.OrdersChosenOrderStockInitOwnership
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersRectangleGreedyTraceMachine

/-! # Packed binary cap to the exact chosen order and reverse digit record

The original packed-cap machine initializes stock. Its real product
owner and retained banks feed the full physical greedy trace. The
true selected product owner feeds canonical binary normalization.
The recorded digits, both dyadic exponent banks, and width template
remain physically unchanged for exact downstream factor emission. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderTraceTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Stock := ChosenOrderStockInitTM2.Bank
abbrev Trace := RecipeTraceFrameTM2.Bank
abbrev Length := RecipeLengthTM2.Bank
abbrev Bank := Stock ⊕ (Trace ⊕ Length)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Stock ⊕ (Trace ⊕ Length)))

abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderStockInitTM2.Alphabet k
  | .inr (.inl k) => RecipeTraceFrameTM2.Alphabet k
  | .inr (.inr k) => RecipeLengthTM2.Alphabet k
abbrev Register := RecipeTraceFrameTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | stock (q : ChosenOrderStockInitTM2.Phase)
  | trace (d : Bool) (q : RecipeGreedyTraceTM2.Phase)
  | length (d a : Bool) (q : RecipeLengthTM2.Phase)
  | done

instance : Inhabited Phase := ⟨.stock default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev stockTemplate : Stock := .inl ChosenOrderStockInitTM2.oldTemplate
abbrev stockCap : Stock := .inl ChosenOrderStockInitTM2.oldCap
abbrev stockRemaining : Stock := .inr ChosenOrderStockInitTM2.levelKey
abbrev stockProduct (d : Bool) : Stock :=
  if d then .inr (.inr (.inr (.inr (.inr (.inl .a1)))))
  else .inr (.inr (.inr (.inr (.inr (.inl .a0)))))
abbrev stockExponent (d : Bool) : Stock :=
  if d then .inr (.inr (.inl .a1)) else .inr (.inr (.inl .a0))
abbrev traceTemplate : Trace := .inl (.inl (.inl (.inr RecipeGreedySuffixTM2.templateKey)))
abbrev traceCap : Trace := .inl (.inl RecipeLayerSelectTM2.sCap)
abbrev traceRemaining : Trace := .inl RecipeTraceFrameTM2.nIn
abbrev traceProduct : Trace := .inl RecipeTraceFrameTM2.cIn
abbrev traceOutput (a : Bool) : Trace := .inl (RecipeTraceFrameTM2.relabel a RecipeTraceFrameTM2.cIn)
abbrev digitKey : Bank := .inr (.inl RecipeTraceFrameTM2.digitBank)
abbrev outputKey : Bank := .inr (.inr .output)

def stockLayout : Layout ChosenOrderStockInitTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def traceHome (d : Bool) (k : Trace) : Σ j : Bank, RecipeTraceFrameTM2.Alphabet k ≃ Alphabet j :=
  if h : k=traceTemplate then ⟨.inl stockTemplate,by subst k;exact Equiv.refl Bool⟩
  else if h : k=traceCap then ⟨.inl stockCap,by subst k;exact Equiv.refl Bool⟩
  else if h : k=traceRemaining then ⟨.inl stockRemaining,by subst k;exact Equiv.refl Unit⟩
  else if h : k=traceProduct then ⟨.inl (stockProduct d),by subst k;cases d <;> exact Equiv.refl Bool⟩
  else ⟨.inr (.inl k),Equiv.refl _⟩

def traceSlot (d : Bool) (k : Trace) := (traceHome d k).1

theorem traceSlot_cases (d : Bool) (k : Trace) : traceSlot d k=
    if k=traceTemplate then .inl stockTemplate else if k=traceCap then .inl stockCap
    else if k=traceRemaining then .inl stockRemaining else if k=traceProduct then .inl (stockProduct d)
    else .inr (.inl k) := by
  unfold traceSlot traceHome
  split_ifs <;> rfl

theorem traceSlot_injective (d : Bool) : Function.Injective (traceSlot d) := by
  intro k l h
  rw [traceSlot_cases,traceSlot_cases] at h
  split_ifs at h <;> cases d <;> simp_all [stockProduct,stockTemplate,stockRemaining,stockCap,
    ChosenOrderStockInitTM2.oldTemplate,ChosenOrderStockInitTM2.oldCap,ChosenOrderStockInitTM2.levelKey,
    ChosenOrderDepthTM2.oldTemplate,ChosenOrderDepthTM2.oldCap]

def traceLayout (d : Bool) : Layout RecipeTraceFrameTM2.Alphabet Alphabet :=
  ⟨⟨traceSlot d,traceSlot_injective d⟩,fun k => (traceHome d k).2⟩

def lengthSlot (d a : Bool) : Length → Bank
  | .original => traceSlot d (traceOutput a)
  | k => .inr (.inr k)

def lengthLayout (d a : Bool) : Layout RecipeLengthTM2.Alphabet Alphabet :=
  ⟨⟨lengthSlot d a, by intro k l h; cases d <;> cases a <;> cases k <;> cases l <;> simp_all [lengthSlot,traceSlot,traceHome,traceOutput,RecipeTraceFrameTM2.relabel,RecipeTraceFrameTM2.swap]⟩,
    fun k => match k with
      | .original => by cases d <;> cases a <;> exact Equiv.refl Bool
      | .saved | .reversed | .output => Equiv.refl Bool
      | .count => Equiv.refl Unit⟩

def machine (A : ℕ) : Phase → Stmt
  | .stock q => relocate stockLayout Phase.stock (fun r => .trace (r.getD false) (.ready false))
      (ChosenOrderStockInitTM2.machine A q)
  | .trace d (.done a) => .load (fun _ => none) (.goto (fun _ => .length d a ⟨.wire,.read⟩))
  | .trace d q => relocate (traceLayout d) (Phase.trace d) (fun _ => .done) (RecipeGreedyTraceTM2.machine q)
  | .length d a q => relocate (lengthLayout d a) (Phase.length d a) (fun _ => .done) (RecipeLengthTM2.machine q)
  | .done => .halt

abbrev inputKey : Bank := .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .original)))))))
def input (bs : List Bool) : Cfg := TM2.init inputKey bs

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | stock q => rw [machine,relocate_calls]; exact ChosenOrderStockInitTM2.stack_calls A q
  | trace d q =>
    cases q <;> first | exact Nat.zero_le _ |
      (simp only [machine,relocate_calls]; exact (RecipeGreedyTraceTM2.stack_calls _).trans (by omega))
  | length d a q => rw [machine,relocate_calls]; exact (RecipeLengthTM2.stack_calls q).trans (by omega)
  | done => exact Nat.zero_le _

private theorem stockView (s : Stacks) (j : Stock) : project stockLayout s j=s (.inl j) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem freshView (s : Stacks) (d : Bool) (j : Trace)
    (h₁ : j≠traceTemplate) (h₂ : j≠traceCap) (h₃ : j≠traceRemaining) (h₄ : j≠traceProduct) :
    project (traceLayout d) s j=s (.inr (.inl j)) := by
  change List.map (traceHome d j).2.symm (s (traceHome d j).1)=s (.inr (.inl j))
  unfold traceHome
  rw [dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃,dite_eq_right h₄]
  exact List.map_id _

private theorem actual_initial_other (N : List Unit) (t R C : List Bool) (k : Trace)
    (ht : k≠traceTemplate) (hr : k≠traceCap) (hn : k≠traceRemaining) (hc : k≠traceProduct) :
    RecipeTraceFrameTM2.frame false [] N t R C [] k=[] := by
  rcases k with ((((k|k)|(k|k))|k)|k)
  · cases k <;> first | rfl | exact False.elim (hn rfl)
  · rcases k with ((((k|(k|(k|k)))|(k|k))|(k|k))|k)
    all_goals cases k <;> first | rfl | exact False.elim (ht rfl)
  · rfl
  · cases k <;> first | exact False.elim (hr rfl) | exact False.elim (hc rfl)
  · cases k <;> rfl
  · rfl

private theorem trace_prepared (s : Stacks) (d : Bool) (D : List Unit) (t R C : List Bool)
    (ht : s (.inl stockTemplate)=t) (hr : s (.inl stockCap)=R) (hn : s (.inl stockRemaining)=D)
    (hp : (if d then s (.inl (stockProduct true)) else s (.inl (stockProduct false)))=C)
    (fresh : ∀ k,s (.inr (.inl k))=[]) :
    project (traceLayout d) s=RecipeTraceFrameTM2.frame false [] D t R C [] := by
  funext k
  by_cases h₁ : k=traceTemplate
  · subst k;change List.map id (s (.inl stockTemplate))=t
    rw [List.map_id,ht]
  by_cases h₂ : k=traceCap
  · subst k;change List.map id (s (.inl stockCap))=R
    rw [List.map_id,hr]
  by_cases h₃ : k=traceRemaining
  · subst k;change List.map id (s (.inl stockRemaining))=D
    rw [List.map_id,hn]
  by_cases h₄ : k=traceProduct
  · subst k
    cases d <;> (change List.map id _=C;rw [List.map_id_fun];exact hp)
  rw [freshView _ _ _ h₁ h₂ h₃ h₄,fresh,actual_initial_other _ _ _ _ _ h₁ h₂ h₃ h₄]

private theorem trace_code (A : ℕ) (d : Bool) (q : RecipeGreedyTraceTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipeGreedyTraceTM2.machine q) v (project (traceLayout d) s)).l.isSome) :
    machine A (.trace d q)=relocate (traceLayout d) (Phase.trace d) (fun _ => .done) (RecipeGreedyTraceTM2.machine q) := by
  cases q <;> first | rfl | cases h

theorem exponent_trace_framed (d a : Bool) (k : Trace) : (.inl (stockExponent a) : Bank)≠traceSlot d k := by
  rw [traceSlot_cases]
  cases d <;> cases a <;> split_ifs <;> intro e <;> cases e

theorem template_trace_owned (d : Bool) : traceSlot d traceTemplate=.inl stockTemplate := by
  cases d <;> rfl

def exponentRead (s : Stacks) (a : Bool) : List Unit :=
  if a then s (.inl (stockExponent true)) else s (.inl (stockExponent false))

def exponents (s : Stacks) := exponentRead s false++exponentRead s true
def digitRecord (s : Stacks) : List (Fin 13) := s digitKey
def template (s : Stacks) : List Bool := s (.inl stockTemplate)
def result (s : Stacks) : List Bool := s outputKey

def timeBound (A u : ℕ) :=
  let L := (u+1)^(A+1)
  let w := 96*L^2+u+1+13
  ChosenOrderStockInitTM2.widthTicks A u+RecipeGreedyTraceBound.traceBound w L+8*w+9

theorem encoded_order_trace {A u R : ℕ} (hR : 0<R) (hu : R<2^u) :
    let L := lastLevel A R+1
    let w := W L R
    let D := depth A R
    let E := Nat.log 2 (R/stock D)
    let r := width (recipe A R)
    ∃ k≤timeBound A u, ∃ v s,
      Ticks (TM2.step (machine A)) k (input (bits u R)) ⟨none,v,s⟩ ∧
      result s=bits (inputLength r) r ∧
      digitRecord s=(RecipeGreedyTraceMachine.trace R D 0 (2^E)).reverse ∧
      exponents s=List.replicate E () ∧ template s=List.replicate w false := by
  intro L w D E r
  let t := List.replicate w false
  let IN := input (bits u R)
  let R' := bits w R
  let C := bits w (2^E)
  let D' := List.replicate D ()
  let trace := (RecipeGreedyTraceMachine.trace R D 0 (2^E)).reverse
  obtain ⟨i,hi,f,d,I,hD,hP,hE,_,hT,hR'⟩ := ChosenOrderStockInitTM2.encoded_stock_init_both (A := A) hu
  have H0 : Related stockLayout Phase.stock (fun r => .trace (r.getD false) (.ready false))
      (ChosenOrderStockInitTM2.input (bits u R)) IN := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [stockView]
    let q : Stock := .inl (.inl (.inl (.inl (.inl (.inl (.inl .original))))))
    change Function.update (β := fun k => List (Alphabet k)) (fun _ => []) (.inl q) (bits u R) (.inl k)=
      Function.update (β := fun k => List (ChosenOrderStockInitTM2.Alphabet k)) (fun _ => []) q (bits u R) k
    by_cases h : k=q
    · subst k
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e)),Function.update_of_ne h]
  obtain ⟨s,S,SP,SF⟩ := halt_to_next stockLayout Phase.stock (fun r => .trace (r.getD false) (.ready false))
    (ChosenOrderStockInitTM2.machine A) (machine A) (fun _ => rfl) I H0
  have sf (k : Stock) : s (.inl k)=f k := by have p := congrFun SP k; rwa [stockView] at p
  have fresh (k : Trace ⊕ Length) : s (.inr k)=[] := SF _ (by
    intro j h
    change (Sum.inr k : Bank)=Sum.inl j at h
    cases h)
  have sfT : s (.inl stockTemplate)=t := (sf _).trans hT
  have sfR : s (.inl stockCap)=R' := (sf _).trans hR'
  have sfD : s (.inl stockRemaining)=D' := (sf _).trans hD
  have sfC : (if d then s (.inl (stockProduct true)) else s (.inl (stockProduct false)))=C := by
    cases d <;> exact (sf _).trans hP
  have E0 : exponents s=List.replicate E () := by
    unfold exponents exponentRead
    simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [sf,sf]
    exact hE
  have H1 : Related (traceLayout d) (Phase.trace d) (fun _ => .done)
      (RecipeGreedyTraceTM2.initial false [] D' t R' C [] (some d))
      (⟨some (.trace d (.ready false)),some d,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    exact trace_prepared s d D' t R' C sfT sfR sfD sfC (fun k => fresh _)
  have hstock : stock D≤R :=
    Nat.findGreatest_spec (P := fun n => stock n≤R) (Nat.zero_le L) (by change 1≤R;omega)
  have hquo : R/stock D≠0 := ne_of_gt ((Nat.le_div_iff_mul_le (stock_pos D)).2
    (by simpa only [Nat.one_mul] using hstock))
  have hfit : 2^E*reserve 0 D≤R := by
    rw [reserve_zero]
    exact (Nat.le_div_iff_mul_le (stock_pos D)).mp (Nat.pow_log_le_self 2 hquo)
  have hlim : D≤L := Nat.findGreatest_le _
  obtain ⟨j,hj,a,J⟩ := RecipeGreedyTraceBound.encoded_uniform L R 0 D (2^E) t (List.length_replicate ..)
    (by positivity) (by omega) hfit [] false (some d)
  have rel : pass R D 0 (2^E)=r := RectangleGreedyTraceMachine.order_trace_recipe A R
  rw [rel,List.append_nil,Nat.zero_add] at J
  obtain ⟨g,G,GP,GF⟩ := StackActiveRelocate.active_to_next (traceLayout d) (Phase.trace d) (fun _ => .done)
    RecipeGreedyTraceTM2.machine (machine A) (trace_code A d) J H1
  have hDig : digitRecord g=trace := by
    have p := congrFun GP RecipeTraceFrameTM2.digitBank
    change List.map id (digitRecord g)=trace at p
    rwa [List.map_id_fun] at p
  have hTemp : template g=t := by
    have p := congrFun GP traceTemplate
    cases a <;> (change List.map id (template g)=t at p; rwa [List.map_id] at p)
  have hExp : exponents g=List.replicate E () := by
    unfold exponents exponentRead
    simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [GF _ (exponent_trace_framed d false),GF _ (exponent_trace_framed d true)]
    exact E0
  have hh : r<2^w := (recipe_fits A R hR).trans_lt (capWidth L R)
  obtain ⟨k,hk,z,K⟩ := RecipeLengthTM2.encoded_length hh
  let out := bits w r
  have hX : Ticks (TM2.step (machine A)) 1 ⟨some (.trace d (.done a)),none,g⟩
      ⟨some (.length d a ⟨.wire,.read⟩),none,g⟩ := ticks_one rfl
  have literalFresh (k : Length) : g (.inr (.inr k))=[] := by
    have hne (l : Trace) : (.inr (.inr k) : Bank)≠traceSlot d l := by
      rw [traceSlot_cases]
      split_ifs <;> intro e <;> cases e
    exact (GF _ hne).trans (fresh _)
  have H2 : Related (lengthLayout d a) (Phase.length d a) (fun _ => .done)
      (RecipeLengthTM2.input out) (⟨some (.length d a ⟨.wire,.read⟩),none,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | original =>
      have p := congrFun GP (traceOutput a)
      cases d <;> cases a <;> (change List.map id _=out at p; exact p)
    | _ =>
      change List.map id _=[]
      rw [List.map_id_fun]
      exact literalFresh _
  obtain ⟨f,F,FP,FF⟩ := halt_to_next (lengthLayout d a) (Phase.length d a) (fun _ => .done)
    RecipeLengthTM2.machine (machine A) (fun _ => rfl) K H2
  have hrOut : result f=bits (inputLength r) r := by
    have q := congrFun FP RecipeLengthTM2.Bank.output
    change List.map id (result f)=bits (inputLength r) r at q
    rwa [List.map_id_fun] at q
  have hD' : digitRecord f=trace := by
    exact (FF _ (by intro k e;cases d <;> cases a <;> cases k <;> cases e)).trans hDig
  have hT' : template f=t := by
    exact (FF _ (by intro k e;cases d <;> cases a <;> cases k <;> cases e)).trans hTemp
  have hE' : exponents f=List.replicate E () := by
    unfold exponents exponentRead
    simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [FF _ (by intro k e;cases d <;> cases a <;> cases k <;> cases e),
      FF _ (by intro k e;cases d <;> cases a <;> cases k <;> cases e)]
    exact hExp
  have hEnd : Ticks (TM2.step (machine A)) 1 ⟨some .done,z,f⟩ ⟨none,z,f⟩ := ticks_one rfl
  have path := ticks_join (ticks_join (ticks_join (ticks_join S G) hX) F) hEnd
  have hbase := RectanglePhysicalSuffixBound.width_from_length A R u hR hu
  have hU : u^(A+1)≤(u+1)^(A+1) := Nat.pow_le_pow_left (by omega : u≤u+1) (A+1)
  have hWW := Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left hU 2)
  have hW : w≤96*((u+1)^(A+1))^2+u+1+13 := by
    have hB : w≤96*(u^(A+1))^2+u+13 := hbase.2
    omega
  have hL : L≤(u+1)^(A+1) :=
    (levels_poly_bits A R).trans ((Nat.pow_le_pow_left hbase.1 (A+1)).trans hU)
  have hclock := RecipeGreedyTraceBound.traceBound_mono hW hL
  refine ⟨_,?_,z,f,path,hrOut,hD',hE',hT'⟩
  change j≤RecipeGreedyTraceBound.traceBound w L at hj
  change k≤8*w+7 at hk
  unfold timeBound
  dsimp only
  omega

theorem input_bound (bs : List Bool) : CountedStackCompiler.Bounded (input bs).stk bs.length := by
  intro k
  change (Function.update (β := fun j => List (Alphabet j)) (fun _ => []) inputKey bs k).length≤bs.length
  by_cases h : k=inputKey
  · subst k
    rw [Function.update_self]
  · rw [Function.update_of_ne h]
    exact Nat.zero_le _

theorem encoded_canonical (A R : ℕ) (hR : 0<R) :
    let u := inputLength R
    let L := lastLevel A R+1
    let w := W L R
    let D := depth A R
    let E := Nat.log 2 (R/stock D)
    let r := width (recipe A R)
    ∃ k≤timeBound A u, ∃ v s,
      Ticks (TM2.step (machine A)) k (input (bits u R)) ⟨none,v,s⟩ ∧
      result s=bits (inputLength r) r ∧
      digitRecord s=(RecipeGreedyTraceMachine.trace R D 0 (2^E)).reverse ∧
      exponents s=List.replicate E () ∧ template s=List.replicate w false :=
  encoded_order_trace (A := A) hR (inputLength_bits hR).2

end Patience.Orders.Query.ChosenOrderTraceTM2
