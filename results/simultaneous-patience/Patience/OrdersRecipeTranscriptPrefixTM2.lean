module
public import Patience.OrdersRecipeTourRecordOwners
public import Patience.OrdersRecipeReceiptFlags
public import Patience.OrdersRecipePreparedQueryLoadTM2
public import Patience.OrdersPreparedTapeCopiesTM2
public import Patience.OrdersStackRegisterLinker
public import Patience.OrdersStackActiveRelocate

/-! # Actual three-copy and selected-record-loading prefix

The finite result label names the existing six possible trace owners.
Each real source word is consumed by its own resize; the resized words
occupy unique residual banks. The prepared factor stream is physically
copied three ways, not substituted in any control transition. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTranscriptPrefixTM2
open Turing Function Patience.Orders.Binary StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Symbol := PreparedTapeCopiesTM2.Symbol
abbrev Result := RecipeTourTraceTM2.Result
abbrev Receipt := RecipeReceiptFlags.Receipt
abbrev Job := {p : RecipeTourTraceTM2.Bank × RecipeTourTraceTM2.Bank // p.1≠p.2}
abbrev Register := Option Symbol × Option Bool

inductive Bank
  | trace (b : RecipeTourTraceTM2.Bank) | copy (b : PreparedTapeCopiesTM2.Bank)
  | template | residual (k : Fin 3) (side : Bool) | saved | rev
deriving DecidableEq, Fintype

def Alphabet : Bank → Type
  | .copy _ => Symbol
  | _ => Bool
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
inductive Phase
  | copy (r : Result) (p : PreparedTapeCopiesTM2.Phase)
  | ready (r : Result) (s : Receipt)
  | load (r : Result) (s : Receipt) (k : Fin 3) (j : Job) (p : RecipePreparedQueryLoadTM2.Phase)
  | loaded (r : Result) (s : Receipt) (k : Fin 3)
  | done (s : Receipt)
  | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def copyReg : RegisterView PreparedTapeCopiesTM2.Register Register :=
  ⟨Prod.fst,fun v => (v,none),fun _ => rfl⟩
def loadReg : RegisterView RecipePreparedQueryLoadTM2.Register Register :=
  ⟨Prod.snd,fun v => (none,v),fun _ => rfl⟩
def copyLayout : Layout PreparedTapeCopiesTM2.Alphabet Alphabet :=
  ⟨⟨Bank.copy,fun _ _ h=>Bank.copy.inj h⟩,fun _=>Equiv.refl _⟩

def lane (k : Fin 3) : PreparedTapeCopiesTM2.Lane :=
  if k.val=0 then .a else if k.val=1 then .b else .c
def tapeBank (k : Fin 3) : Bank := .copy (.output (lane k))

def loadSlot (k : Fin 3) (j : Job) : RecipePreparedQueryLoadTM2.Bank → Bank
  | .template => .template | .rawRow => .trace j.1.1 | .rawCol => .trace j.1.2
  | .row => .residual k true | .col => .residual k false
  | .saved => .saved | .rev => .rev | .stream => tapeBank k

def loadLayout (k : Fin 3) (j : Job) : Layout RecipePreparedQueryLoadTM2.Alphabet Alphabet :=
  ⟨⟨loadSlot k j,by
      intro a b h
      cases a <;> cases b <;> simp_all [loadSlot,tapeBank]
      all_goals first | exact False.elim (j.2 (by assumption)) | exact False.elim (j.2 (by symm;assumption))⟩,
      fun b=>by cases b <;> exact Equiv.refl _⟩

def choose (r : Result) (s : Receipt) : Phase :=
  if hk : s.count.val<3 then
    let k : Fin 3 := ⟨s.count.val,hk⟩
    match RecipeTourTraceTM2.recordOwnerAt r k with
    | none => .done s
    | some p => if hp : p.1≠p.2 then .load r s k ⟨p,hp⟩ (.resize true .target) else .invalid
  else .done s

def machine : Phase → Stmt
  | .copy r p => relocate copyLayout (Phase.copy r) (fun _=>.ready r .nil)
      (liftStmt copyReg (PreparedTapeCopiesTM2.machine p))
  | .ready r s => .load (fun _=>loadReg.put none) (.goto (fun _=>choose r s))
  | .load r s k j p => relocate (loadLayout k j) (Phase.load r s k j) (fun _=>.loaded r s k)
      (liftStmt loadReg (RecipePreparedQueryLoadTM2.machine p))
  | .loaded .. | .done _ | .invalid => .halt

def initial (r : Result) (t : List Symbol) (z : List Bool) (s : RecipeTourTraceTM2.Stacks) : Cfg :=
  ⟨some (.copy r .scan),copyReg.put none,fun b => match b with
    | .trace k => s k
    | .copy .original => t
    | .template => z
    | _ => []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | copy r p => rw [machine,relocate_calls,lift_calls];exact PreparedTapeCopiesTM2.stack_calls p
  | load r s k j p => rw [machine,relocate_calls,lift_calls];exact RecipePreparedQueryLoadTM2.stack_calls p
  | _ => exact Nat.zero_le _

theorem copied (r : Result) (t : List Symbol) (s : Stacks)
    (h : project copyLayout s=PreparedTapeCopiesTM2.bank (PreparedTapeCopiesMachine.start t)) :
    ∃ n≤10*t.length+5,∃ v f,
      Ticks (TM2.step machine) n ⟨some (.copy r .scan),copyReg.put none,s⟩
        ⟨some (.ready r .nil),v,f⟩ ∧
      project copyLayout f=PreparedTapeCopiesTM2.bank ⟨.done,[],PreparedTapeCopiesMachine.Banks.empty,⟨t,t,t⟩⟩ ∧
      (∀ b, (∀ k,b≠copyLayout.slot k) → f b=s b) := by
  obtain ⟨n,hn,v,H⟩ := PreparedTapeCopiesTM2.encoded_three t none
  have H' := lift_run copyReg PreparedTapeCopiesTM2.machine H
  obtain ⟨f,F,FP,FF⟩ := halt_to_next copyLayout (Phase.copy r) (fun _=>.ready r .nil)
    (liftStmt copyReg ∘ PreparedTapeCopiesTM2.machine) machine (fun _=>rfl) H'
      (b:=⟨some (.copy r .scan),copyReg.put none,s⟩) ⟨rfl,rfl,h⟩
  exact ⟨n,hn,copyReg.put v,f,F,FP,FF⟩

theorem loaded {u w i j : ℕ} (r : Result) (receipt : Receipt) (k : Fin 3)
    (job : Job) (s : Stacks) (t : List Symbol) (z : List Bool) (hz : z.length=w)
    (hi : i<2^u) (hj : j<2^u)
    (h : project (loadLayout k job) s=RecipePreparedQueryLoadTM2.owned z (bits u i) (bits u j) [] [] t) :
    ∃ n≤RecipePreparedQueryLoadMachine.price u w+1,∃ v f,
      Ticks (TM2.step machine) n ⟨some (.load r receipt k job (.resize true .target)),loadReg.put none,s⟩
        ⟨some (.loaded r receipt k),v,f⟩ ∧
      project (loadLayout k job) f=RecipePreparedQueryLoadTM2.owned z [] [] (bits w i) (bits w j) t ∧
      (∀ b, (∀ x,b≠(loadLayout k job).slot x) → f b=s b) := by
  obtain ⟨n,hn,v,H⟩ := RecipePreparedQueryLoadTM2.encoded_load t z hz hi hj none
  have H' := lift_run loadReg RecipePreparedQueryLoadTM2.machine H
  obtain ⟨f,F,FP,FF⟩ := halt_to_next (loadLayout k job) (Phase.load r receipt k job)
    (fun _=>.loaded r receipt k) (liftStmt loadReg ∘ RecipePreparedQueryLoadTM2.machine) machine (fun _=>rfl) H'
    (b:=⟨some (.load r receipt k job (.resize true .target)),loadReg.put none,s⟩) ⟨rfl,rfl,h⟩
  exact ⟨n,hn,loadReg.put v,f,F,FP,FF⟩

def laneIndex : PreparedTapeCopiesTM2.Lane → Fin 3
  | .a => 0 | .b => 1 | .c => 2

theorem laneIndex_lane (k : Fin 3) : laneIndex (lane k)=k := by fin_cases k <;> rfl

theorem record_distinct (r : Result) (k : Fin 3)
    (p : RecipeTourTraceTM2.Bank × RecipeTourTraceTM2.Bank)
    (h : RecipeTourTraceTM2.recordOwnerAt r k=some p) : p.1≠p.2 := by
  have hm : p∈RecipeTourTraceTM2.recordOwners r := List.mem_of_getElem? h
  have hn := RecipeTourTraceTM2.recordOwners_distinct r
  have H (xs : List (RecipeTourTraceTM2.Bank × RecipeTourTraceTM2.Bank))
      (hm : p∈xs) (hn : (xs.flatMap (fun q=>[q.1,q.2])).Nodup) : p.1≠p.2 := by
    induction xs with
    | nil => simp at hm
    | cons a as ih =>
      simp only [List.flatMap_cons,List.nodup_append] at hn
      rcases List.mem_cons.mp hm with h|h
      · subst a
        simpa using hn.1
      · exact ih h hn.2.1
  exact H _ hm hn

theorem route_job (r : Result) (receipt : Receipt) (k : Fin 3) (job : Job)
    (hk : receipt.count.val=k.val)
    (h : RecipeTourTraceTM2.recordOwnerAt r k=some job.1) (v : Register) (s : Stacks) :
    TM2.step machine ⟨some (.ready r receipt),v,s⟩=
      some ⟨some (.load r receipt k job (.resize true .target)),loadReg.put none,s⟩ := by
  have hl : receipt.count.val<3 := hk ▸ k.isLt
  have eq : (⟨receipt.count.val,hl⟩ : Fin 3)=k := Fin.ext hk
  simp [TM2.step,machine,TM2.stepAux,choose,hl,eq,h,job.2]

theorem route_empty (r : Result) (receipt : Receipt) (v : Register) (s : Stacks)
    (h : (RecipeTourTraceTM2.recordOwners r).length≤receipt.count.val) :
    TM2.step machine ⟨some (.ready r receipt),v,s⟩=
      some ⟨some (.done receipt),loadReg.put none,s⟩ := by
  by_cases hl : receipt.count.val<3
  · have H : RecipeTourTraceTM2.recordOwnerAt r ⟨receipt.count.val,hl⟩=none := List.getElem?_eq_none h
    simp [TM2.step,machine,TM2.stepAux,choose,hl,H]
  · simp [TM2.step,machine,TM2.stepAux,choose,hl]

def owned (z : List Bool) (s : RecipeTourTraceTM2.Stacks)
    (t : Fin 3 → List Symbol) (res : Fin 3 → Bool → List Bool) : Stacks
  | .trace b => s b
  | .copy (.output k) => t (laneIndex k)
  | .template => z
  | .residual k b => res k b
  | _ => []

theorem owned_tape (z : List Bool) (s : RecipeTourTraceTM2.Stacks)
    (t : Fin 3 → List Symbol) (res : Fin 3 → Bool → List Bool) (k : Fin 3) :
    owned z s t res (tapeBank k)=t k := by
  change t (laneIndex (lane k))=t k
  rw [laneIndex_lane]

theorem encoded_copy (r : Result) (t : List Symbol) (z : List Bool) (s : RecipeTourTraceTM2.Stacks) :
    ∃ n≤10*t.length+5,∃ v,
      Ticks (TM2.step machine) n (initial r t z s)
        ⟨some (.ready r .nil),v,owned z s (fun _=>t) (fun _ _=>[])⟩ := by
  obtain ⟨n,hn,v,f,F,FP,FF⟩ := copied r t (initial r t z s).stk (by
    funext b
    cases b with
    | original => change List.map id t=t;exact List.map_id _
    | saved k => cases k <;> rfl
    | output k => cases k <;> rfl)
  have eq : f=owned z s (fun _=>t) (fun _ _=>[]) := by
    funext b
    cases b with
    | trace b => exact FF _ (by intro k;cases k <;> simp [copyLayout])
    | copy b =>
      have h := congrFun FP b
      change List.map id (f (.copy b))=_ at h
      rw [List.map_id_fun] at h
      cases b with
      | original => exact h
      | saved k => cases k <;> exact h
      | output k => cases k <;> exact h
    | template => exact FF _ (by intro k;cases k <;> simp [copyLayout])
    | residual k b => exact FF _ (by intro k;cases k <;> simp [copyLayout])
    | saved => exact FF _ (by intro k;cases k <;> simp [copyLayout])
    | rev => exact FF _ (by intro k;cases k <;> simp [copyLayout])
  rw [eq] at F
  exact ⟨n,hn,v,F⟩

def clearJob (job : Job) (s : RecipeTourTraceTM2.Stacks) : RecipeTourTraceTM2.Stacks :=
  update (update s job.1.1 []) job.1.2 []

def setResidual (k : Fin 3) (l r : List Bool) (s : Fin 3 → Bool → List Bool) :=
  update s k (fun b=>if b then l else r)

theorem load_view (z : List Bool) (s : RecipeTourTraceTM2.Stacks)
    (t : Fin 3 → List Symbol) (res : Fin 3 → Bool → List Bool) (k : Fin 3) (job : Job) :
    project (loadLayout k job) (owned z s t res)=
      RecipePreparedQueryLoadTM2.owned z (s job.1.1) (s job.1.2) (res k true) (res k false) (t k) := by
  funext b
  cases b <;> (change List.map id _=_;rw [List.map_id_fun];try rfl)
  change owned z s t res (tapeBank k)=t k
  rw [owned_tape]

theorem encoded_load {u w i j : ℕ} (r : Result) (receipt : Receipt) (k : Fin 3)
    (job : Job) (z : List Bool) (hz : z.length=w)
    (s : RecipeTourTraceTM2.Stacks) (t : Fin 3 → List Symbol) (res : Fin 3 → Bool → List Bool)
    (hrow : s job.1.1=bits u i) (hcol : s job.1.2=bits u j)
    (hres : ∀ b,res k b=[]) (hi : i<2^u) (hj : j<2^u)
    (hk : receipt.count.val=k.val) (hjob : RecipeTourTraceTM2.recordOwnerAt r k=some job.1)
    (v : Register) :
    ∃ n≤RecipePreparedQueryLoadMachine.price u w+2,∃ v',
      Ticks (TM2.step machine) n ⟨some (.ready r receipt),v,owned z s t res⟩
        ⟨some (.loaded r receipt k),v',owned z (clearJob job s) t
          (setResidual k (bits w i) (bits w j) res)⟩ := by
  let f0 := owned z s t res
  let f1 := owned z (clearJob job s) t (setResidual k (bits w i) (bits w j) res)
  have H0 : project (loadLayout k job) f0=
      RecipePreparedQueryLoadTM2.owned z (bits u i) (bits u j) [] [] (t k) := by
    rw [load_view,hrow,hcol,hres true,hres false]
  obtain ⟨n,hn,v',f,F,FP,FF⟩ := loaded r receipt k job f0 (t k) z hz hi hj H0
  have eq : f=f1 := by
    apply StackActiveRelocate.frame_eq (loadLayout k job)
    · rw [FP,load_view]
      have e0 : clearJob job s job.1.1=[] := by simp [clearJob,update_of_ne job.2]
      have e1 : clearJob job s job.1.2=[] := by simp [clearJob]
      simp only [e0,e1,setResidual,update_self,ite_true,Bool.false_eq_true,ite_false]
    · intro b hb
      rw [FF _ hb]
      cases b with
      | trace a =>
        have ha : a≠job.1.1 := by intro e;subst a;exact hb .rawRow rfl
        have ha' : a≠job.1.2 := by intro e;subst a;exact hb .rawCol rfl
        change s a=clearJob job s a
        simp [clearJob,update_of_ne ha,update_of_ne ha']
      | residual k' b =>
        have hne : k'≠k := by
          intro e;subst k'
          cases b
          · exact hb .col rfl
          · exact hb .row rfl
        change res k' b=setResidual k (bits w i) (bits w j) res k' b
        simp [setResidual,update_of_ne hne]
      | copy b => cases b <;> rfl
      | template | saved | rev => rfl
  rw [eq] at F
  exact ⟨n+1,by omega,v',.cons (route_job r receipt k job hk hjob v f0) F⟩

noncomputable section
deriving instance Fintype for Phase
instance (b : Bank) : Fintype (Alphabet b) := by
  cases b with
  | copy _ => exact inferInstanceAs (Fintype Symbol)
  | trace _ | template | residual _ _ | saved | rev => exact inferInstanceAs (Fintype Bool)
end

end Patience.Orders.Query.RecipeTranscriptPrefixTM2
