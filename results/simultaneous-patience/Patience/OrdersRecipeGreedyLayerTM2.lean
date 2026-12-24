module
public import Patience.OrdersRecipeLayerSelectTM2

/-! # Full original greedy layer with a physical renewed prefix

After the original finite selector, regenerate the winning exchange
and multiply the old prefix. Physically retire the old suffix,
prefix and exchange. Level, remaining length, cap and template
survive in their real owners; the new prefix is the product bank. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyLayerTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Front := RecipeLayerSelectTM2.Bank
abbrev Reset := RecipeGeneratedExchangeTM2.Bank
abbrev Prod := RecipeGreedyProductTM2.Bank
abbrev Bank := Front ⊕ Prod

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Front ⊕ Prod))

abbrev Alphabet : Bank → Type
  | .inl k => RecipeLayerSelectTM2.Alphabet k
  | .inr _ => Bool
abbrev Register := RecipeLayerSelectTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
inductive Phase
  | front (q : RecipeLayerSelectTM2.Phase)
  | renew (a : Bool) (m : Fin 13) (q : RecipeExchangeResetTM2.Phase)
  | product (a : Bool) (m : Fin 13) (q : RecipeGreedyProductTM2.Phase)
  | clearZ (a : Bool) (m : Fin 13)
  | clearC (m : Fin 13)
  | clearE (m : Fin 13)
  | done (m : Fin 13)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev oldPrefix : Bank := .inl RecipeLayerSelectTM2.sPrefix
abbrev oldSuffix (a : Bool) : Bank := .inl (RecipeLayerSelectTM2.sReserve a)
abbrev candidate : Bank := .inl (.inr (.inl (.inl RecipeExchangeResetTM2.outKey)))
abbrev outKey : Bank := .inr .out

def frontLayout : Layout RecipeLayerSelectTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def resetLayout (a : Bool) : Layout RecipeGeneratedExchangeTM2.Alphabet Alphabet :=
  ⟨⟨fun k => .inl (RecipeLayerSelectTM2.digitSlot a (.inl k)),
    fun _ _ h => Sum.inl_injective (RecipeLayerSelectTM2.digitSlot_injective a (Sum.inl_injective h))⟩,
    fun k => (RecipeLayerSelectTM2.digitHome a (.inl k)).2⟩
def productSlot : Prod → Bank
  | .left => oldPrefix | .right => candidate | k => .inr k
def productLayout : Layout RecipeGreedyProductTM2.Alphabet Alphabet :=
  ⟨⟨productSlot,by intro k l h;cases k <;> cases l <;> simp_all [productSlot]⟩,
    fun k => match k with
      | .left | .right | .wireSave | .rev | .out | .mulSave | .packet | .inner _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .front (.digit a (.selected m)) => .goto (fun _ => .renew a m (.generate (.base m (.pref (.seed false)))))
  | .front q => relocate frontLayout Phase.front (fun _ => .done 0) (RecipeLayerSelectTM2.machine q)
  | .renew a m q => relocate (resetLayout a) (Phase.renew a m) (fun _ => .product a m (.wire .read))
      (RecipeExchangeResetTM2.machine q)
  | .product a m q => relocate productLayout (Phase.product a m) (fun _ => .clearZ a m)
      (RecipeGreedyProductTM2.machine q)
  | .clearZ a m => StackBankDrain.loop (oldSuffix a) (.clearZ a m) (.clearC m)
  | .clearC m => StackBankDrain.loop oldPrefix (.clearC m) (.clearE m)
  | .clearE m => StackBankDrain.loop candidate (.clearE m) (.done m)
  | .done _ => .halt

def owned (s : RecipeLayerSelectTM2.Stacks) (out : List Bool) : Stacks
  | .inl k => s k
  | .inr .out => out
  | .inr _ => []

def initial (u n : List Unit) (t R C : List Bool) (v : Register) : Cfg :=
  ⟨some (.front (.suffix (.level .read))),v,owned (RecipeLayerSelectTM2.initial u n t R C v).stk []⟩

def selected (u n : List Unit) (t R C Z : List Bool) (a : Bool) : Stacks :=
  owned (RecipeLayerSelectTM2.prepared u n t R C Z a) []
def finished (u n : List Unit) (t R out : List Bool) : Stacks :=
  owned (RecipeLayerSelectTM2.prepared u n t R [] [] false) out
def tailPrice (j w : ℕ) (m : Fin 13) :=
  1+RecipeExchangeResetTM2.price j w m+RecipeGreedyProductTM2.price w+3*(w+1)
def price (w j n : ℕ) (m : Fin 13) := RecipeLayerSelectTM2.price w j n+tailPrice j w m

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | front q =>
    cases q with
    | digit a q =>
      cases q <;> first | exact Nat.zero_le _ |
        (simp only [machine,relocate_calls]; exact RecipeLayerSelectTM2.stack_calls _)
    | suffix | done => simp only [machine,relocate_calls]; exact RecipeLayerSelectTM2.stack_calls _
  | renew a m q => rw [machine,relocate_calls]; exact RecipeExchangeResetTM2.stack_calls q
  | product a m q => rw [machine,relocate_calls]; exact RecipeGreedyProductTM2.stack_calls q
  | clearZ | clearC | clearE => rw [machine,StackBankDrain.stack_calls]
  | done => exact Nat.zero_le _

private theorem frontView (s : Stacks) (k : Front) : project frontLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private def productRead (s : Stacks) : Prod → List Bool
  | .left => s oldPrefix
  | .right => s candidate
  | k => s (.inr k)
private theorem productView (s : Stacks) (k : Prod) : project productLayout s k=productRead s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem renewView (s : RecipeLayerSelectTM2.Stacks) (out : List Bool) (a : Bool) (k : Reset) :
    project (resetLayout a) (owned s out) k=project (RecipeLayerSelectTM2.digitLayout a) s (.inl k) :=
  rfl

private theorem renew_bank (a : Bool) :
    (resetLayout a).slot RecipeExchangeResetTM2.outKey=candidate := by
  cases a <;> rfl
private theorem product_bank : productLayout.slot RecipeGreedyProductTM2.Bank.out=outKey := rfl

private theorem update_view {K : Type} {Γ : K → Type} [DecidableEq K]
    (l : Layout Γ Alphabet) (s : Stacks) (k : K) (x : List (Γ k)) :
    project l (update s (l.slot k) (List.map (l.symbols k) x))=update (project l s) k x := by
  funext j
  by_cases h : j=k
  · subst j
    rw [update_self]
    unfold project
    rw [update_self,List.map_map]
    have eq : (l.symbols k).symm ∘ l.symbols k=id := by
      funext z
      exact Equiv.symm_apply_apply _ _
    rw [eq,List.map_id]
  · rw [update_of_ne h]
    unfold project
    rw [update_of_ne (fun e => h (l.slot.injective e))]

private theorem update_renew (a : Bool) (s : Stacks) (E : List Bool) :
    project (resetLayout a) (update s candidate E)=
      update (project (resetLayout a) s) RecipeExchangeResetTM2.outKey E := by
  cases a
  · have h := update_view (resetLayout false) s RecipeExchangeResetTM2.outKey E
    change project (resetLayout false) (update s candidate (List.map id E))=_ at h
    rwa [List.map_id] at h
  · have h := update_view (resetLayout true) s RecipeExchangeResetTM2.outKey E
    change project (resetLayout true) (update s candidate (List.map id E))=_ at h
    rwa [List.map_id] at h

private theorem left_park (q : RecipeLayerSelectTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipeLayerSelectTM2.machine q) v (project frontLayout s)).l.isSome) :
    machine (.front q)=relocate frontLayout Phase.front (fun _ => .done 0) (RecipeLayerSelectTM2.machine q) := by
  cases q with
  | digit a q => cases q <;> first | rfl | cases h
  | suffix | done => rfl

private theorem cleanup_eq (u n : List Unit) (t R C Z E out : List Bool) (a : Bool) :
    update (update (update (update (update (selected u n t R C Z a) candidate E) outKey out)
        (oldSuffix a) []) oldPrefix []) candidate []=finished u n t R out := by
  funext k
  by_cases h : k=candidate
  · subst k
    rw [update_self]
    rfl
  rw [update_of_ne h]
  by_cases hp : k=oldPrefix
  · subst k
    rw [update_self]
    rfl
  rw [update_of_ne hp]
  by_cases hz : k=oldSuffix a
  · subst k
    rw [update_self]
    cases a <;> rfl
  rw [update_of_ne hz]
  by_cases ho : k=outKey
  · subst k
    rw [update_self]
    rfl
  rw [update_of_ne ho,update_of_ne h]
  rcases k with ((k|(k|k))|k)
  · rcases k with (k|(k|k))
    · cases k <;> rfl
    · rfl
    · cases k <;> first | rfl | (cases a <;> first | rfl | exact False.elim (hz rfl))
  · rfl
  · cases k <;> first | rfl | exact False.elim (hp rfl)
  · cases k <;> first | rfl | exact False.elim (ho rfl)

theorem encoded_finish {w j n R c z : ℕ} (t : List Bool) (ht : t.length=w) (a : Bool) (m : Fin 13)
    (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w)
    (hc : 0<c) (hh : c*exchange j m.val<2^w) (v : Register) :
    ∃ k≤tailPrice j w m, ∃ r,
      Ticks (TM2.step machine) k
        ⟨some (.front (.digit a (.selected m))),v,
          selected (List.replicate j ()) (List.replicate n ()) t (bits w R) (bits w c) (bits w z) a⟩
        ⟨some (.done m),r,finished (List.replicate j ()) (List.replicate n ()) t
          (bits w R) (bits w (c*exchange j m.val))⟩ := by
  let J := List.replicate j ()
  let N := List.replicate n ()
  let R' := bits w R
  let C := bits w c
  let Z := bits w z
  let e := exchange j m.val
  let E := bits w e
  let O := bits w (c*e)
  let s := selected J N t R' C Z a
  let s₁ := update s candidate E
  let s₂ := update s₁ outKey O
  have he₀ : 0<e := by unfold e exchange baseFactor raisedFactor; positivity
  have hc' : c<2^w := (Nat.le_mul_of_pos_right c he₀).trans_lt hh
  have he : e<2^w := (Nat.le_mul_of_pos_left e hc).trans_lt hh
  have first : Ticks (TM2.step machine) 1 ⟨some (.front (.digit a (.selected m))),v,s⟩
      ⟨some (.renew a m (.generate (.base m (.pref (.seed false))))),v,s⟩ := ticks_one rfl
  have hproj : project (resetLayout a) s=RecipeExchangeResetTM2.finished J t [] := by
    funext k
    rw [show project (resetLayout a) s k=
      project (RecipeLayerSelectTM2.digitLayout a) (RecipeLayerSelectTM2.prepared J N t R' C Z a) (.inl k) from renewView _ _ _ _]
    rw [RecipeLayerSelectTM2.project_prepared]
    rfl
  obtain ⟨i,hi,r,I⟩ := RecipeExchangeResetTM2.encoded_reset t ht m ha hb (by rwa [exchangeCode_val]) v
  rw [exchangeCode_val] at I
  have H0 : Related (resetLayout a) (Phase.renew a m) (fun _ => .product a m (.wire .read))
      (RecipeExchangeResetTM2.initial m J t v)
      (⟨some (.renew a m (.generate (.base m (.pref (.seed false))))),v,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,hproj.trans ?_⟩
    funext k
    have q := congrFun (RecipeGeneratedTrialTM2.initial_frame m J t R' C Z v)
      (Sum.inl k : RecipeGeneratedTrialTM2.Bank)
    exact q.symm
  obtain ⟨f,F,FP,FF⟩ := halt_to_next (resetLayout a) (Phase.renew a m) (fun _ => .product a m (.wire .read))
    RecipeExchangeResetTM2.machine machine (fun _ => rfl) I H0
  have h1 : project (resetLayout a) s₁=RecipeExchangeResetTM2.finished J t E := by
    change project (resetLayout a) (update s candidate E)=_
    rw [update_renew,hproj]
    funext k
    by_cases h : k=RecipeExchangeResetTM2.outKey
    · subst k;rw [update_self];rfl
    · rw [update_of_ne h]
      rcases k with (((k|(k|(k|k)))|(k|k))|(((k|(k|(k|k)))|(k|k))|((k|k)|((k|k)|(k|k)))))
      all_goals cases k <;> first | rfl | exact False.elim (h rfl)
  have hF : f=s₁ :=
    StackActiveRelocate.frame_eq (resetLayout a) f s₁ (FP.trans h1.symm) (by
      intro k hk
      rw [FF k hk]
      exact (update_of_ne (renew_bank a ▸ hk RecipeExchangeResetTM2.outKey) _ _).symm)
  rw [hF] at F
  obtain ⟨l,hl,d,D⟩ := RecipeGreedyProductTM2.encoded_product hc' he hh r
  have hPrep : project productLayout s₁=RecipeGreedyProductTM2.owned C E [] := by
    funext k
    rw [productView]
    cases k with
    | right =>
      change update s candidate E candidate=E
      exact update_self _ _ _
    | left =>
      change update s candidate E oldPrefix=C
      rw [update_of_ne (by decide)]
      rfl
    | _ =>
      simp only [productRead,RecipeGreedyProductTM2.owned]
      unfold s₁
      rw [update_of_ne (by decide +revert)]
      rfl
  have H1 : Related productLayout (Phase.product a m) (fun _ => .clearZ a m)
      (RecipeGreedyProductTM2.input C E r) (⟨some (.product a m (.wire .read)),r,s₁⟩ : Cfg) :=
    ⟨rfl,rfl,hPrep⟩
  obtain ⟨g,G,GP,GF⟩ := halt_to_next productLayout (Phase.product a m) (fun _ => .clearZ a m)
    RecipeGreedyProductTM2.machine machine (fun _ => rfl) D H1
  have h2 : project productLayout s₂=RecipeGreedyProductTM2.owned C E O := by
    have q := update_view productLayout s₁ RecipeGreedyProductTM2.Bank.out O
    change project productLayout (update s₁ outKey (List.map id O))=
      update (project productLayout s₁) RecipeGreedyProductTM2.Bank.out O at q
    rw [List.map_id,hPrep] at q
    change project productLayout s₂=_ at q
    rw [q]
    funext k; cases k <;> first | exact update_self _ _ _ | (rw [update_of_ne (by decide +revert)];rfl)
  have hG : g=s₂ :=
    StackActiveRelocate.frame_eq productLayout g s₂ (GP.trans h2.symm) (by
      intro k hk
      rw [GF k hk]
      exact (update_of_ne (product_bank ▸ hk RecipeGreedyProductTM2.Bank.out) _ _).symm)
  rw [hG] at G
  let s₃ := update s₂ (oldSuffix a) []
  let s₄ := update s₃ oldPrefix []
  have cZ := StackBankDrain.drain machine (oldSuffix a) (.clearZ a m) (.clearC m) rfl s₂ d
  have cC := StackBankDrain.drain machine oldPrefix (.clearC m) (.clearE m) rfl s₃ none
  have cE := StackBankDrain.drain machine candidate (.clearE m) (.done m) rfl s₄ none
  have finish : update s₄ candidate []=finished J N t R' O := cleanup_eq J N t R' C Z E O a
  rw [finish] at cE
  have hZ : (s₂ (oldSuffix a)).length=w := by
    unfold s₂ s₁
    cases a <;> rw [update_of_ne (by decide),update_of_ne (by decide)] <;> exact bits_length _ _
  have hC : s₃ oldPrefix=C := by
    unfold s₃ s₂ s₁
    cases a <;> rw [update_of_ne (by decide),update_of_ne (by decide),update_of_ne (by decide)] <;> rfl
  have hE : s₄ candidate=E := by
    unfold s₄ s₃ s₂ s₁
    cases a <;> rw [update_of_ne (by decide),update_of_ne (by decide),update_of_ne (by decide),update_self]
  rw [hZ] at cZ
  rw [hC,show C.length=w from bits_length _ _] at cC
  rw [hE,show E.length=w from bits_length _ _] at cE
  have path := ticks_join (ticks_join (ticks_join (ticks_join (ticks_join first F) G) cZ) cC) cE
  exact ⟨_,by unfold tailPrice;omega,none,path⟩

theorem encoded_layer (L R c j n : ℕ) (t : List Bool) (ht : t.length=W L R)
    (hc : 0<c) (hL : j+1+n≤L) (h : c*reserve j (n+1)≤R) (v : Register) :
    let w := W L R
    let z := reserve (j+1) n
    ∃ (m : Fin 13) (k : ℕ), k≤price w j n m ∧ ∃ r,
      Ticks (TM2.step machine) k (initial (List.replicate j ()) (List.replicate n ()) t (bits w R) (bits w c) v)
        ⟨some (.done m),r,finished (List.replicate j ()) (List.replicate n ()) t
          (bits w R) (bits w (c*exchange j m.val))⟩ ∧ m.val=pick R c j z := by
  intro w z
  let J := List.replicate j ()
  let N := List.replicate n ()
  let R' := bits w R
  let C := bits w c
  let Z := bits w z
  obtain ⟨i,hi,a,m,r,I,hm⟩ := RecipeLayerSelectTM2.encoded_select L R c j n t ht hc hL h v
  have H0 : Related frontLayout Phase.front (fun _ => .done 0)
      (RecipeLayerSelectTM2.initial J N t R' C v) (initial J N t R' C v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [frontView];rfl
  obtain ⟨s,S,SP,SF⟩ := StackActiveRelocate.active_to_next frontLayout Phase.front (fun _ => .done 0)
    RecipeLayerSelectTM2.machine machine left_park I H0
  have hS : s=selected J N t R' C Z a := by
    funext k
    rcases k with (k|k)
    · have q := congrFun SP k
      rwa [frontView] at q
    · cases k <;> exact SF _ (by intro j eq;cases eq)
  rw [hS] at S
  have hz : 0<z := reserve_pos (j+1) n
  have hbase : c*baseFactor j^12*z≤R := by simpa only [reserve_succ,Nat.mul_assoc,z] using h
  have hfit : c*exchange j m.val*z≤R := by
    rw [hm]
    exact Nat.findGreatest_spec (P := fun k => c*exchange j k*z≤R) (Nat.zero_le 12)
      (by simpa only [exchange_zero] using hbase)
  have hh := ((Nat.le_mul_of_pos_right (c*exchange j m.val) hz).trans hfit).trans_lt (capWidth L R)
  obtain ⟨ha,hb⟩ := RecipeGeneratedExchange.source_factor_fits L R j (by omega)
  obtain ⟨l,hl,v',F⟩ := encoded_finish (n := n) t ht a m ha hb hc hh r
  change i≤RecipeLayerSelectTM2.price w j n at hi
  change l≤tailPrice j w m at hl
  exact ⟨m,i+l,by unfold price; omega,v',ticks_join S F,hm⟩

end Patience.Orders.Query.RecipeGreedyLayerTM2
