module
public import Patience.OrdersChosenOrderTraceOneTape
public import Patience.OrdersRecipeRecordStreamTM2
public import Patience.OrdersRectanglePreparedTensorMachine

/-! # Actual expanded source factor tape from original packed cap

Attach the literal factor-record emitter to the actual chosen-order
trace. The emitted tensor-source tape is exact, not a prefilled
abstract list. The canonical selected integer remains in its own
physical output bank. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderFactorsTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Order := ChosenOrderTraceTM2.Bank
abbrev Emit := RecipeRecordStreamTM2.Bank
abbrev Bank := Order ⊕ Emit

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Order ⊕ Emit))

abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderTraceTM2.Alphabet k
  | .inr k => RecipeRecordStreamTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := ChosenOrderTraceTM2.Register
inductive Phase
  | order (q : ChosenOrderTraceTM2.Phase)
  | emit (q : RecipeRecordStreamTM2.Phase)
  | done
instance : Inhabited Phase := ⟨.order default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev inputKey : Bank := .inl ChosenOrderTraceTM2.inputKey
abbrev orderKey : Bank := .inl ChosenOrderTraceTM2.outputKey
abbrev outKey : Bank := .inr (.inl .out)
abbrev wideKey : Bank := .inr (.inl .wide)
abbrev tKey : Order := .inl ChosenOrderTraceTM2.stockTemplate
abbrev eKey (a : Bool) : Order := .inl (ChosenOrderTraceTM2.stockExponent a)
abbrev dKey : Order := ChosenOrderTraceTM2.digitKey

def orderLayout : Layout ChosenOrderTraceTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def emitHome (k : Emit) : Σ j : Bank, RecipeRecordStreamTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl .template => ⟨.inl tKey,Equiv.refl Bool⟩
  | .inl .exp0 => ⟨.inl (eKey false),Equiv.refl Unit⟩
  | .inl .exp1 => ⟨.inl (eKey true),Equiv.refl Unit⟩
  | .inl .reverseDigits => ⟨.inl dKey,Equiv.refl (Fin 13)⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def emitSlot (k : Emit) := (emitHome k).1

theorem emitSlot_injective : Function.Injective emitSlot := by
  rintro (k|k) (l|l) h
  · cases k <;> cases l <;> simp_all [emitSlot,emitHome,tKey,eKey,dKey,
      ChosenOrderTraceTM2.stockExponent,ChosenOrderTraceTM2.stockTemplate,ChosenOrderStockInitTM2.oldTemplate]
  · cases k <;> simp_all [emitSlot,emitHome]
  · cases l <;> simp_all [emitSlot,emitHome]
  · exact Sum.inr_injective h

def emitLayout : Layout RecipeRecordStreamTM2.Alphabet Alphabet :=
  ⟨⟨emitSlot,emitSlot_injective⟩,fun k => (emitHome k).2⟩

def machine (A : ℕ) : Phase → Stmt
  | .order q => relocate orderLayout Phase.order (fun _ => .emit (.pre (.copy (.take (.mask true)))))
      (ChosenOrderTraceTM2.machine A q)
  | .emit q => relocate emitLayout Phase.emit (fun _ => .done) (RecipeRecordStreamTM2.machine q)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init inputKey bs

def result (s : Stacks) : List Bool := s orderKey
def payload (s : Stacks) : List TensorStreamGenerator.Symbol := s outKey
def originalTemplate (s : Stacks) : List Bool := s (.inl tKey)
def wideTemplate (s : Stacks) : List Bool := s wideKey

def emissionBound (w L u : ℕ) :=
  12*w+16+u*(9*(w+1)+13)+2*L+L*RecipeGreedySuffixRecordsTM2.layerBound w L+3

def timeBound (A u : ℕ) :=
  let L := u^(A+1)
  let w := 96*L^2+u+13
  ChosenOrderTraceTM2.timeBound A u+emissionBound w L u+1

private theorem layer_mono {w w' L L' : ℕ} (hw : w≤w') (hL : L≤L') :
    RecipeGreedySuffixRecordsTM2.layerBound w L≤RecipeGreedySuffixRecordsTM2.layerBound w' L' := by
  unfold RecipeGreedySuffixRecordsTM2.layerBound RecipeRecordGroupTM2.basePrice
    RecipeRecordGroupTM2.raisedPrice RecipePaleyRecordTM2.price RecipePaleyPrepareTM2.price
    RecipeRaisedPowerPrefixTM2.price RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
    RecipePowerMachine.localPrice
  gcongr

theorem emission_price_le {w w' e u L L' : ℕ} (d : List (Fin 13)) (hd : d.length≤L)
    (hw : w≤w') (hL : L≤L') (he : e≤u) : RecipeRecordStreamTM2.price w e d≤emissionBound w' L' u := by
  have p := RecipeRecordStreamTM2.price_bound w e L d hd
  have e' : e*(9*(w+1)+13)≤u*(9*(w'+1)+13) := by gcongr
  have d' : d.length*RecipeGreedySuffixRecordsTM2.layerBound w L≤
      L'*RecipeGreedySuffixRecordsTM2.layerBound w' L' :=
    Nat.mul_le_mul (hd.trans hL) (layer_mono hw hL)
  unfold RecipeRecordPreludeTM2.price RecipeTwoPrefixTM2.price at p
  unfold emissionBound
  omega

theorem stack_calls (A : ℕ) (q : Phase) : stackCalls (machine A q)≤max (A+1) 14 := by
  cases q with
  | order q => rw [machine,relocate_calls]; exact (ChosenOrderTraceTM2.stack_calls A q).trans (by omega)
  | emit q => rw [machine,relocate_calls]; exact (RecipeRecordStreamTM2.stack_calls q).trans (by omega)
  | done => exact Nat.zero_le _

private theorem orderView (s : Stacks) (k : Order) : project orderLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem emit_prepared (s : Stacks) (t : List Bool) (e0 e1 : List Unit) (d : List (Fin 13))
    (ht : s (.inl tKey)=t) (h0 : s (.inl (eKey false))=e0) (h1 : s (.inl (eKey true))=e1)
    (hd : s (.inl dKey)=d) (fresh : ∀ k,s (.inr k)=[]) (v : Register) :
    project emitLayout s=(RecipeRecordStreamTM2.input t e0 e1 d v).stk := by
  funext k
  rcases k with (k|k)
  · cases k <;> first
      | (change List.map id (s (.inl tKey))=t;rw [List.map_id,ht])
      | (change List.map id (s (.inl (eKey false)))=e0;rw [List.map_id,h0])
      | (change List.map id (s (.inl (eKey true)))=e1;rw [List.map_id,h1])
      | (change List.map id (s (.inl dKey))=d;rw [List.map_id,hd])
      | (change List.map id _=[];rw [List.map_id_fun];exact fresh _)
  · have h : RecipeGreedySuffixRecordsTM2.owned [] [] [] [] k=[] := by
      by_cases hl : k=RecipeGreedySuffixRecordsTM2.level
      · subst k;rfl
      by_cases ht : k=RecipeGreedySuffixRecordsTM2.template
      · subst k;rfl
      by_cases ho : k=RecipeGreedySuffixRecordsTM2.out
      · subst k;rfl
      by_cases hd : k=RecipeGreedySuffixRecordsTM2.digits
      · subst k;rfl
      exact RecipeGreedySuffixRecordsTM2.owned_other _ _ _ _ _ hl ht ho hd
    change List.map id (s (.inr (.inr k)))=RecipeGreedySuffixRecordsTM2.owned [] [] [] [] k
    rw [List.map_id,fresh,h]

theorem encoded_factor_record {A u R : ℕ} (hR : 0<R) (hu : R<2^u) :
    let w := W (lastLevel A R+1) R
    let ord := width (recipe A R)
    ∃ k≤timeBound A u, ∃ v s,
      Ticks (TM2.step (machine A)) k (input (bits u R)) ⟨none,v,s⟩ ∧
      result s=bits (inputLength ord) ord ∧
      payload s=TensorStreamGenerator.input w (recipe A R) ∧
      originalTemplate s=List.replicate w false ∧ wideTemplate s=List.replicate (w+1) false := by
  intro w ord
  let L := lastLevel A R+1
  let D := depth A R
  let E := Nat.log 2 (R/stock D)
  let d := (RecipeGreedyTraceMachine.trace R D 0 (2^E)).reverse
  let t := List.replicate w false
  obtain ⟨i,hi,v,f,I,hOrder,hD,hE,hT⟩ := ChosenOrderTraceTM2.encoded_order_trace (A := A) hR hu
  have H0 : Related orderLayout Phase.order (fun _ => .emit (.pre (.copy (.take (.mask true)))))
      (ChosenOrderTraceTM2.input (bits u R)) (input (bits u R)) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [orderView]
    change Function.update (β := fun k => List (Alphabet k)) (fun _ => []) inputKey (bits u R) (.inl k)=
      Function.update (β := fun k => List (ChosenOrderTraceTM2.Alphabet k)) (fun _ => [])
        ChosenOrderTraceTM2.inputKey (bits u R) k
    by_cases h : k=ChosenOrderTraceTM2.inputKey
    · subst k;rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e)),Function.update_of_ne h]
  obtain ⟨s,S,SP,SF⟩ := halt_to_next orderLayout Phase.order (fun _ => .emit (.pre (.copy (.take (.mask true)))))
    (ChosenOrderTraceTM2.machine A) (machine A) (fun _ => rfl) I H0
  have sf (k : Order) : s (.inl k)=f k := by have p := congrFun SP k; rwa [orderView] at p
  let e0 : List Unit := s (.inl (eKey false))
  let e1 : List Unit := s (.inl (eKey true))
  have ecat : e0++e1=List.replicate E () := by
    unfold e0 e1
    rw [sf,sf]
    exact hE
  have elen : e0.length+e1.length=E := by
    have e := congrArg List.length ecat
    rwa [List.length_append,List.length_replicate] at e
  have hd : d.length≤L := by
    simp only [d,List.length_reverse,RectanglePreparedTensorMachine.trace_length]
    exact Nat.findGreatest_le _
  have ht : t.length=W L R := List.length_replicate ..
  have fresh (k : Emit) : s (.inr k)=[] := SF _ (by intro k h; cases h)
  have H1 : Related emitLayout Phase.emit (fun _ => .done) (RecipeRecordStreamTM2.input t e0 e1 d v)
      (⟨some (.emit (.pre (.copy (.take (.mask true))))),v,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    exact emit_prepared s t e0 e1 d ((sf _).trans hT) rfl rfl ((sf _).trans hD) fresh v
  obtain ⟨j,hj,z,J⟩ := RecipeRecordStreamTM2.encoded_stream L R e0 e1 d hd t ht v
  rw [elen] at hj J
  obtain ⟨g,G,GP,GF⟩ := halt_to_next emitLayout Phase.emit (fun _ => .done)
    RecipeRecordStreamTM2.machine (machine A) (fun _ => rfl) J H1
  have ordKeep : result g=bits (inputLength ord) ord := by
    have e := GF orderKey (by intro j eq;rcases j with (j|j) <;> first | cases eq | (cases j <;> cases eq))
    exact (e.trans (sf ChosenOrderTraceTM2.outputKey)).trans hOrder
  have hRecipe : List.replicate E Factor.two++RecipeGreedyTraceMachine.expand 0 d.reverse=recipe A R := by
    simpa only [d,List.reverse_reverse] using RectangleGreedyTraceMachine.width_trace_recipe A R
  have stream : payload g=TensorStreamGenerator.input w (recipe A R) := by
    have q := congrFun GP (.inl .out)
    change List.map id (payload g)=TensorStreamGenerator.input w
      (List.replicate E Factor.two++RecipeGreedyTraceMachine.expand 0 d.reverse) at q
    rwa [List.map_id,hRecipe] at q
  have tr : originalTemplate g=t := by
    have q := congrFun GP (.inl .template)
    change List.map id (originalTemplate g)=t at q
    rwa [List.map_id] at q
  have tr' : wideTemplate g=List.replicate (w+1) false := by
    have q := congrFun GP (.inl .wide)
    change List.map id (wideTemplate g)=t++[false] at q
    rw [List.map_id] at q
    exact q.trans (List.replicate_succ' ..).symm
  have stop : Ticks (TM2.step (machine A)) 1 ⟨some .done,z,g⟩ ⟨none,z,g⟩ := ticks_one rfl
  obtain ⟨hU,hW⟩ := RectanglePhysicalSuffixBound.width_from_length A R u hR hu
  have hL : L≤u^(A+1) := (levels_poly_bits A R).trans (Nat.pow_le_pow_left hU _)
  have hE' : E≤u := by
    have h := Nat.log_mono_right (b := 2) (Nat.div_le_self R (stock D))
    change E≤Nat.log 2 R at h
    unfold inputLength at hU
    omega
  have clock := hj.trans (emission_price_le d hd hW hL hE')
  refine ⟨i+j+1,?_,z,g,ticks_join (ticks_join S G) stop,ordKeep,stream,tr,tr'⟩
  unfold timeBound
  dsimp only
  omega

end Patience.Orders.Query.ChosenOrderFactorsTM2
