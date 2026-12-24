module
public import Patience.OrdersRecipeRecordPreludeTM2
public import Patience.OrdersRecipeSuffixRecordCost
public import Patience.OrdersRecipeRecordStreamMachine

/-! # Actual standard selected-digit record stream
The prefix and suffix emit to one payload owner. The real widened
template and reversed digit owner are passed in place. The caller's
original template, width and all inactive banks remain framed. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRecordStreamTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Pre := RecipeRecordPreludeTM2.Bank
abbrev Suf := RecipeGreedySuffixRecordsTM2.Bank
abbrev Bank := Pre ⊕ Suf
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Pre ⊕ Suf))
abbrev Alphabet : Bank → Type
  | .inl b => RecipeRecordPreludeTM2.Alphabet b
  | .inr b => RecipeGreedySuffixRecordsTM2.Alphabet b
abbrev Register := ConditionalTM2.Register

inductive Phase
  | pre (p : RecipeRecordPreludeTM2.Phase)
  | suffix (p : RecipeGreedySuffixRecordsTM2.Phase)
  | done

instance : Finite Phase := by
  let f : Phase → RecipeRecordPreludeTM2.Phase ⊕ (RecipeGreedySuffixRecordsTM2.Phase ⊕ Unit) :=
    fun
    | .pre p => .inl p
    | .suffix p => .inr (.inl p)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.pre (.copy (.take (.mask true)))⟩
noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase
noncomputable instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl b => RecipeRecordPreludeTM2.bankSymbols b
  | .inr b => RecipeGreedySuffixRecordsTM2.bankSymbols b

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

abbrev template : Bank := .inl .template
abbrev widthCount : Bank := .inl .widthCount
abbrev exp0 : Bank := .inl .exp0
abbrev exp1 : Bank := .inl .exp1
abbrev digits : Bank := .inl .reverseDigits
abbrev out : Bank := .inl .out
abbrev level : Bank := .inr RecipeGreedySuffixRecordsTM2.level

def preLayout : Layout RecipeRecordPreludeTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def home (k : Suf) : Σ b : Bank, RecipeGreedySuffixRecordsTM2.Alphabet k ≃ Alphabet b :=
  if ht : k=RecipeGreedySuffixRecordsTM2.template then
    ⟨.inl .wide,by subst k; exact Equiv.refl Bool⟩
  else if ho : k=RecipeGreedySuffixRecordsTM2.out then
    ⟨.inl .out,by subst k; exact Equiv.refl TensorStreamGenerator.Symbol⟩
  else if hd : k=RecipeGreedySuffixRecordsTM2.digits then
    ⟨.inl .forwardDigits,by subst k; exact Equiv.refl (Fin 13)⟩
  else ⟨.inr k,Equiv.refl _⟩

def slot (k : Suf) : Bank := (home k).1
theorem slot_cases (k : Suf) :
    slot k=if k=RecipeGreedySuffixRecordsTM2.template then .inl .wide
      else if k=RecipeGreedySuffixRecordsTM2.out then .inl .out
      else if k=RecipeGreedySuffixRecordsTM2.digits then .inl .forwardDigits else .inr k := by
  unfold slot home
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem slots_injective : Injective slot := by
  intro k l h
  rw [slot_cases,slot_cases] at h
  by_cases ht : k=RecipeGreedySuffixRecordsTM2.template <;>
    by_cases gt : l=RecipeGreedySuffixRecordsTM2.template <;>
    by_cases ho : k=RecipeGreedySuffixRecordsTM2.out <;>
    by_cases go : l=RecipeGreedySuffixRecordsTM2.out <;>
    by_cases hd : k=RecipeGreedySuffixRecordsTM2.digits <;>
    by_cases gd : l=RecipeGreedySuffixRecordsTM2.digits <;>
    simp_all only [ite_true,ite_false,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]

def suffixLayout : Layout RecipeGreedySuffixRecordsTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def machine : Phase → Stmt
  | .pre p => relocate preLayout Phase.pre (fun _ => .suffix .ready) (RecipeRecordPreludeTM2.machine p)
  | .suffix p => relocate suffixLayout Phase.suffix (fun _ => .done) (RecipeGreedySuffixRecordsTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤14 := by
  cases p with
  | pre p => rw [machine,relocate_calls]; exact RecipeRecordPreludeTM2.stack_calls p
  | suffix p => rw [machine,relocate_calls]; exact RecipeGreedySuffixRecordsTM2.stack_calls p
  | done => exact Nat.zero_le _

structure Values where
  pre : RecipeRecordPreludeTM2.Values
  level : List Unit := []

def owned (s : Values) : Stacks
  | .inl k => RecipeRecordPreludeTM2.owned s.pre k
  | .inr k => RecipeGreedySuffixRecordsTM2.owned s.level [] [] [] k

def input (t : List Bool) (e0 e1 : List Unit) (d : List (Fin 13)) (v : Register) : Cfg :=
  ⟨some (.pre (.copy (.take (.mask true)))),v,
    owned ⟨{template := t,exp0 := e0,exp1 := e1,reverseDigits := d},[]⟩⟩

def finished (w e : ℕ) (t : List Bool) (d : List (Fin 13)) : Values :=
  ⟨{(RecipeRecordPreludeTM2.completed w e t d) with forwardDigits := [],out := TensorStreamGenerator.input w (List.replicate e Factor.two++RecipeGreedyTraceMachine.expand 0 d.reverse)},
    List.replicate d.length ()⟩

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ pc, machine (tag pc)=relocate e tag finish (child pc))
    {p : L} {v v' : Register} {s s' : Values} {n : ℕ}
    (h : Ticks (TM2.step child) n
      ⟨some p,v,project e (owned s)⟩ ⟨none,v',project e (owned s')⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → owned s' j=owned s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,owned s⟩
      ⟨some (finish v'),v',owned s'⟩ := by
  obtain ⟨t,ht,hProj,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b := ⟨some (tag p),v,owned s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=owned s' := by
    funext j
    by_cases hmem : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hmem
      have hh := congrFun hProj k
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) hh
    · have hne : ∀ k, j≠e.slot k := fun k hk => hmem ⟨k,hk⟩
      exact (hFrame _ hne).trans (hf _ hne).symm
  simpa only [hS] using ht





theorem pre_round {w : ℕ} (t : List Bool) (ht : t.length=w) (e0 e1 : List Unit)
    (d : List (Fin 13)) (v : Register) :
    ∃ n≤RecipeRecordPreludeTM2.price w (e0.length+e1.length) d.length, ∃ r,
      Ticks (TM2.step machine) n (input t e0 e1 d v)
        ⟨some (.suffix .ready),r,owned ⟨RecipeRecordPreludeTM2.completed w (e0.length+e1.length) t d,[]⟩⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipeRecordPreludeTM2.encoded_prelude t ht e0 e1 d v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact preLayout Phase.pre (fun _ => .suffix .ready) RecipeRecordPreludeTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b)
    all_goals change List.map id _ = _; rw [List.map_id_fun]; rfl
  · intro j hj
    cases j with
    | inl j => exact False.elim (hj j rfl)
    | inr j => rfl

private theorem suffix_view (s : Values) :
    project suffixLayout (owned s)=RecipeGreedySuffixRecordsTM2.owned s.level
      s.pre.wide s.pre.forwardDigits s.pre.out := by
  funext k
  by_cases ht : k=RecipeGreedySuffixRecordsTM2.template
  · subst k
    change List.map id _ = _
    rw [List.map_id_fun]; rfl
  by_cases ho : k=RecipeGreedySuffixRecordsTM2.out
  · subst k
    change List.map id _ = _
    rw [List.map_id_fun]; rfl
  by_cases hd : k=RecipeGreedySuffixRecordsTM2.digits
  · subst k
    change List.map id _ = _
    rw [List.map_id_fun]; rfl
  by_cases hl : k=RecipeGreedySuffixRecordsTM2.level
  · subst k
    change List.map id _ = _
    rw [List.map_id_fun]; rfl
  · have h₁ := RecipeGreedySuffixRecordsTM2.owned_other s.level [] [] [] k hl ht ho hd
    have h₂ := RecipeGreedySuffixRecordsTM2.owned_other s.level s.pre.wide s.pre.forwardDigits s.pre.out k hl ht ho hd
    have hh : home k=⟨.inr k,Equiv.refl _⟩ := by
      simp [home,ht,ho,hd]
    change (owned s (home k).1).map (home k).2.symm=_
    rw [hh]
    change List.map id (RecipeGreedySuffixRecordsTM2.owned s.level [] [] [] k)=_
    rw [List.map_id_fun,h₁,h₂]; rfl

theorem suffix_round (L R j : ℕ) (s : Values) (v : Register)
    (ht : s.pre.wide.length=W L R+1) (h : j+s.pre.forwardDigits.length≤L)
    (hl : s.level=List.replicate j ()) :
    let w := W L R
    ∃ n≤RecipeGreedySuffixRecordsTM2.price w j s.pre.forwardDigits, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.suffix .ready),v,owned s⟩
        ⟨some .done,r,owned ⟨{s.pre with forwardDigits := [],out := TensorStreamGenerator.input w (RecipeGreedyTraceMachine.expand j s.pre.forwardDigits)++s.pre.out},
          List.replicate (j+s.pre.forwardDigits.length) ()⟩⟩ := by
  intro w
  obtain ⟨k,hk,r,hRun⟩ := RecipeGreedySuffixRecordsTM2.encoded_suffix L R j
    s.pre.wide ht s.pre.forwardDigits h s.pre.out v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact suffixLayout Phase.suffix (fun _ => .done) RecipeGreedySuffixRecordsTM2.machine (fun _ => rfl)
  · simpa only [suffix_view,RecipeGreedySuffixRecordsTM2.initial,hl] using hRun
  · intro b hb
    cases b with
    | inl b =>
      cases b <;> first | rfl |
        (exfalso; exact hb RecipeGreedySuffixRecordsTM2.digits rfl) |
        (exfalso; exact hb RecipeGreedySuffixRecordsTM2.out rfl)
    | inr b =>
      have hLevel : b≠RecipeGreedySuffixRecordsTM2.level := by
        intro e; subst b
        exact hb RecipeGreedySuffixRecordsTM2.level rfl
      by_cases ht : b=RecipeGreedySuffixRecordsTM2.template
      · subst b; rfl
      by_cases ho : b=RecipeGreedySuffixRecordsTM2.out
      · subst b; rfl
      by_cases hd : b=RecipeGreedySuffixRecordsTM2.digits
      · subst b; rfl
      change RecipeGreedySuffixRecordsTM2.owned _ [] [] [] b =
        RecipeGreedySuffixRecordsTM2.owned _ [] [] [] b
      rw [RecipeGreedySuffixRecordsTM2.owned_other _ _ _ _ _ hLevel ht ho hd,
        RecipeGreedySuffixRecordsTM2.owned_other _ _ _ _ _ hLevel ht ho hd]

def price (w e : ℕ) (d : List (Fin 13)) :=
  RecipeRecordPreludeTM2.price w e d.length+RecipeGreedySuffixRecordsTM2.price w 0 d.reverse+1

theorem encoded_stream (L R : ℕ) (e0 e1 : List Unit) (d : List (Fin 13)) (hd : d.length≤L)
    (t : List Bool) (ht : t.length=W L R) (v : Register) :
    let w := W L R
    let e := e0.length+e1.length
    ∃ n≤price w e d, ∃ r, Ticks (TM2.step machine) n (input t e0 e1 d v)
      ⟨none,r,owned (finished w e t d)⟩ := by
  intro w e
  let s₁ : Values := ⟨RecipeRecordPreludeTM2.completed w e t d,[]⟩
  let s₂ : Values := finished w e t d
  obtain ⟨i,hi,r₁,h₁⟩ := pre_round t ht e0 e1 d v
  have h₁' : Ticks (TM2.step machine) i (input t e0 e1 d v) ⟨some (.suffix .ready),r₁,owned s₁⟩ := h₁
  have ht' : s₁.pre.wide.length=W L R+1 := by simp [s₁,RecipeRecordPreludeTM2.completed,ht]
  have hd' : 0+s₁.pre.forwardDigits.length≤L := by simpa [s₁,RecipeRecordPreludeTM2.completed] using hd
  obtain ⟨j,hj,r₂,h₂⟩ := suffix_round L R 0 s₁ r₁ ht' hd' rfl
  have h₂' : Ticks (TM2.step machine) j ⟨some (.suffix .ready),r₁,owned s₁⟩ ⟨some .done,r₂,owned s₂⟩ := by
    simpa only [s₁,s₂,finished,RecipeRecordPreludeTM2.completed,Nat.zero_add,List.length_reverse,
      RecipeRecordGroupMachine.source_input_append] using h₂
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,r₂,owned s₂⟩ ⟨none,r₂,owned s₂⟩ := ticks_one rfl
  refine ⟨i+j+1,?_,r₂,ticks_join (ticks_join h₁' h₂') stop⟩
  unfold price
  exact Nat.add_le_add_right (Nat.add_le_add hi hj) 1

theorem price_bound (w e L : ℕ) (d : List (Fin 13)) (h : d.length≤L) :
    price w e d≤RecipeRecordPreludeTM2.price w e d.length+
      d.length*RecipeGreedySuffixRecordsTM2.layerBound w L+3 := by
  have hb := RecipeGreedySuffixRecordsTM2.price_bound w L 0 d.reverse
    (by simpa only [Nat.zero_add,List.length_reverse] using h)
  simp only [List.length_reverse] at hb
  unfold price
  omega

open Turing.TM2to1

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem source_endpoint (L R : ℕ) (e0 e1 : List Unit) (d : List (Fin 13)) (hd : d.length≤L)
    (t : List Bool) (ht : t.length=W L R) (v : Register) :
    let w := W L R
    let e := e0.length+e1.length
    let payload := TensorStreamGenerator.input w (List.replicate e Factor.two++RecipeGreedyTraceMachine.expand 0 d.reverse)
    RecipeRecordStreamMachine.Within (RecipeRecordStreamMachine.price w e d)
      (RecipeRecordStreamMachine.start (List.replicate e ()) d t)
      (.suffix (List.replicate (w+1) ()) (.done (List.replicate d.length ()) (t++[false]) payload)) ∧
    ∃ n≤price w e d, ∃ r, Ticks (TM2.step machine) n (input t e0 e1 d v)
      ⟨none,r,owned (finished w e t d)⟩ :=
  ⟨RecipeRecordStreamMachine.physical_record_stream L R _ d hd t ht,
    encoded_stream L R e0 e1 d hd t ht v⟩

end Patience.Orders.Query.RecipeRecordStreamTM2
