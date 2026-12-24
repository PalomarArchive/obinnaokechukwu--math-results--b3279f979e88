module
public import Patience.OrdersRecipeTranscriptPrefixTM2
public import Patience.OrdersPreparedTensorReadTM2

/-! # Actual fixed three-read prepared tensor transcript
Every record is selected by the finite original trace result. The real
loader consumes its two recorded address owners, and the actual tensor
reader consumes the separately owned factor tape at the same slot.
Only one finite receipt bit is appended per actual completed read. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTranscriptTM2
open Turing Function Patience.Orders.Binary StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Symbol := RecipeTranscriptPrefixTM2.Symbol
abbrev Receipt := RecipeTranscriptPrefixTM2.Receipt
abbrev Result := RecipeTranscriptPrefixTM2.Result
abbrev Register := RecipeTranscriptPrefixTM2.Register × PreparedTensorReadTM2.Register
abbrev Bank := RecipeTranscriptPrefixTM2.Bank ⊕ PreparedTensorReadTM2.Bank
def Alphabet : Bank → Type
  | .inl b => RecipeTranscriptPrefixTM2.Alphabet b
  | .inr b => PreparedTensorReadTM2.Alphabet b
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
inductive Phase
  | prefix (p : RecipeTranscriptPrefixTM2.Phase)
  | read (r : Result) (s : Receipt) (k : Fin 3) (p : PreparedTensorReadTM2.Phase)
  | done (s : Receipt) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def prefixReg : RegisterView RecipeTranscriptPrefixTM2.Register Register :=
  ⟨Prod.fst,fun v=>(v,none),fun _=>rfl⟩
def readReg : RegisterView PreparedTensorReadTM2.Register Register :=
  ⟨Prod.snd,fun v=>((none,none),v),fun _=>rfl⟩

def prefixLayout : Layout RecipeTranscriptPrefixTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl _⟩

def readSlot (k : Fin 3) : PreparedTensorReadTM2.Bank → Bank
  | .input .source => .inl (RecipeTranscriptPrefixTM2.tapeBank k)
  | .input (.radix (.raw b)) => .inl (.residual k b)
  | b => .inr b

def readLayout (k : Fin 3) : Layout PreparedTensorReadTM2.Alphabet Alphabet :=
  ⟨⟨readSlot k,by
    intro a b h
    cases a <;> cases b <;> (try cases_type PreparedHeadInputsTM2.Bank) <;>
      (try cases_type PreparedHeadInputsTM2.Bank) <;>
      (try cases_type RadixFactorHeadInputsTM2.Bank) <;>
      (try cases_type RadixFactorHeadInputsTM2.Bank) <;>
      simp_all [readSlot,RecipeTranscriptPrefixTM2.tapeBank]⟩,
    fun b=>by cases b with
      | input b => cases b with | radix b => cases b <;> rfl | _ => rfl
      | factor _ => rfl⟩

def readStart : PreparedTensorReadTM2.Phase := .parse true (.parse .readTag)
def readSeed : PreparedTensorReadTM2.Register := PreparedTensorReadTM2.headReg.put (none,none)

noncomputable def machine : Phase → Stmt
  | .prefix (.loaded r s k) =>
      .load (fun _=>readReg.put readSeed) (.goto (fun _=>.read r s k readStart))
  | .prefix (.done s) => .goto (fun _=>.done s)
  | .prefix p => relocate prefixLayout Phase.prefix (fun _=>.invalid)
      (liftStmt prefixReg (RecipeTranscriptPrefixTM2.machine p))
  | .read r s _k (.done bit) =>
      .load (fun _=>prefixReg.put (none,none)) (.goto (fun _=>
        match s.push bit with | none=>.invalid | some s'=>.prefix (.ready r s')))
  | .read r s k p => relocate (readLayout k) (Phase.read r s k) (fun _=>.invalid)
      (liftStmt readReg (PreparedTensorReadTM2.machine p))
  | .done _ | .invalid => .halt

def owned (s : RecipeTranscriptPrefixTM2.Stacks) : Stacks
  | .inl b => s b
  | .inr _ => []

def initial (r : Result) (t : List Symbol) (z : List Bool) (s : RecipeTourTraceTM2.Stacks) : Cfg :=
  ⟨some (.prefix (.copy r .scan)),prefixReg.put (none,none),owned (RecipeTranscriptPrefixTM2.initial r t z s).stk⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | «prefix» p =>
    cases p <;> first | exact Nat.zero_le _ |
      (simp only [machine,relocate_calls,lift_calls];exact (RecipeTranscriptPrefixTM2.stack_calls _).trans (by decide))
  | read r s k p =>
    cases p <;> first | exact Nat.zero_le _ |
      (simp only [machine,relocate_calls,lift_calls];exact PreparedTensorReadTM2.stack_calls _)
  | _ => exact Nat.zero_le _

theorem prefix_view (s : RecipeTranscriptPrefixTM2.Stacks) : project prefixLayout (owned s)=s := by
  funext b;change List.map id _=_;exact List.map_id _

private theorem prefixCode (p : RecipeTranscriptPrefixTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (liftStmt prefixReg (RecipeTranscriptPrefixTM2.machine p)) v (project prefixLayout s)).l.isSome) :
    machine (.prefix p)=relocate prefixLayout Phase.prefix (fun _=>.invalid)
      (liftStmt prefixReg (RecipeTranscriptPrefixTM2.machine p)) := by
  cases p <;> first | rfl | exact False.elim (by simp [RecipeTranscriptPrefixTM2.machine,liftStmt,TM2.stepAux] at h)

theorem prefix_run {p q : RecipeTranscriptPrefixTM2.Phase} {v r : RecipeTranscriptPrefixTM2.Register}
    {s t : RecipeTranscriptPrefixTM2.Stacks} {n : ℕ}
    (h : Ticks (TM2.step RecipeTranscriptPrefixTM2.machine) n ⟨some p,v,s⟩ ⟨some q,r,t⟩) :
    Ticks (TM2.step machine) n ⟨some (.prefix p),prefixReg.put v,owned s⟩
      ⟨some (.prefix q),prefixReg.put r,owned t⟩ := by
  have H := lift_run prefixReg RecipeTranscriptPrefixTM2.machine h
  obtain ⟨f,F,FP,FF⟩ := StackActiveRelocate.active_to_next prefixLayout Phase.prefix (fun _=>.invalid)
    (liftStmt prefixReg ∘ RecipeTranscriptPrefixTM2.machine) machine prefixCode H
      (b:=⟨some (.prefix p),prefixReg.put v,owned s⟩) ⟨rfl,rfl,prefix_view _⟩
  have eq : f=owned t := by
    apply StackActiveRelocate.frame_eq prefixLayout
    · rw [FP,prefix_view]
    · intro b hb
      rw [FF _ hb]
      cases b with
      | inl b => exact False.elim (hb b rfl)
      | inr b => rfl
  rwa [eq] at F

private theorem readCode (r : Result) (s : Receipt) (k : Fin 3)
    (p : PreparedTensorReadTM2.Phase) (v : Register) (f : Stacks)
    (h : (TM2.stepAux (liftStmt readReg (PreparedTensorReadTM2.machine p)) v (project (readLayout k) f)).l.isSome) :
    machine (.read r s k p)=relocate (readLayout k) (Phase.read r s k) (fun _=>.invalid)
      (liftStmt readReg (PreparedTensorReadTM2.machine p)) := by
  cases p <;> first | rfl | exact False.elim (by simp [PreparedTensorReadTM2.machine,liftStmt,TM2.stepAux] at h)

open RecipeTranscriptPrefixTM2 (tapeBank lane laneIndex setResidual clearJob)

theorem read_view (k : Fin 3) (z : List Bool) (s : RecipeTourTraceTM2.Stacks)
    (t : Fin 3 → List Symbol) (res : Fin 3 → Bool → List Bool) :
    project (readLayout k) (owned (RecipeTranscriptPrefixTM2.owned z s t res))=
      (PreparedTensorReadTM2.start (t k) (res k true) (res k false)).stk := by
  funext b
  cases b with
  | input b =>
    cases b with
    | source =>
      change List.map id (RecipeTranscriptPrefixTM2.owned z s t res (tapeBank k))=t k
      rw [List.map_id_fun,RecipeTranscriptPrefixTM2.owned_tape];rfl
    | degree => rfl
    | radix b =>
      cases b with
      | raw b => cases b <;> (change List.map id _=_;exact List.map_id _)
      | div b c => cases b <;> cases c <;> first | rfl | (rename_i d;cases d <;> rfl)
      | payload b => cases b <;> rfl
      | _ => rfl
  | factor b => rfl

private theorem lane_laneIndex (k : PreparedTapeCopiesTM2.Lane) : lane (laneIndex k)=k := by cases k <;> rfl

theorem read_once {w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (i j : Fin (width fs)) (r : Result) (receipt receipt' : Receipt) (k : Fin 3)
    (z : List Bool) (s : RecipeTourTraceTM2.Stacks) (t : Fin 3 → List Symbol) (res : Fin 3 → Bool → List Bool)
    (ht : t k=TensorStreamMachine.prepared w fs)
    (hr : res k true=bits w i.val) (hc : res k false=bits w j.val)
    (hpush : receipt.push (oracle fs i.val j.val)=some receipt') (v : Register) :
    ∃ n≤PreparedTensorReadTM2.readPrice w fs+2,
      Ticks (TM2.step machine) n
        ⟨some (.prefix (.loaded r receipt k)),v,owned (RecipeTranscriptPrefixTM2.owned z s t res)⟩
        ⟨some (.prefix (.ready r receipt')),prefixReg.put (none,none),
          owned (RecipeTranscriptPrefixTM2.owned z s (update t k [])
             (setResidual k (bits w 0) (bits w 0) res))⟩ := by
  let f0 := owned (RecipeTranscriptPrefixTM2.owned z s t res)
  let f1 := owned (RecipeTranscriptPrefixTM2.owned z s (update t k [])
      (setResidual k (bits w 0) (bits w 0) res))
  obtain ⟨n,hn,H⟩ := PreparedTensorReadTM2.encoded_read hw fs hF i j
  have H' := lift_run readReg PreparedTensorReadTM2.machine H
  have HV : project (readLayout k) f0=
      (PreparedTensorReadTM2.start (TensorStreamMachine.prepared w fs) (bits w i.val) (bits w j.val)).stk := by
    rw [read_view,ht,hr,hc]
  obtain ⟨f,F,FP,FF⟩ := StackActiveRelocate.active_to_next (readLayout k) (Phase.read r receipt k) (fun _=>.invalid)
    (liftStmt readReg ∘ PreparedTensorReadTM2.machine) machine (readCode r receipt k) H'
      (b:=⟨some (.read r receipt k readStart),readReg.put readSeed,f0⟩) ⟨rfl,rfl,HV⟩
  have eq : f=f1 := by
    apply StackActiveRelocate.frame_eq (readLayout k)
    · rw [FP,read_view]
      simp only [update_self,setResidual,ite_self]
      rfl
    · intro b hb
      rw [FF _ hb]
      cases b with
      | inr b => rfl
      | inl b =>
        cases b with
        | copy b =>
          cases b with
          | output l =>
            have he : laneIndex l≠k := by
              intro E
              exact hb (.input .source) (by change _ = Sum.inl (tapeBank k);rw [←E];simp [tapeBank,lane_laneIndex])
            change t (laneIndex l)=update t k [] (laneIndex l)
            rw [update_of_ne he]
          | _ => rfl
        | residual l b =>
          have he : l≠k := by
            intro E;subst l;exact hb (.input (.radix (.raw b))) rfl
          change res l b=setResidual k (bits w 0) (bits w 0) res l b
          rw [setResidual,update_of_ne he]
        | trace _ | template | saved | rev => rfl
  rw [eq] at F
  have enter : TM2.step machine ⟨some (.prefix (.loaded r receipt k)),v,f0⟩=
      some ⟨some (.read r receipt k readStart),readReg.put readSeed,f0⟩ := rfl
  have exit : TM2.step machine
      ⟨some (.read r receipt k (.done (oracle fs i.val j.val))),readReg.put readSeed,f1⟩=
      some ⟨some (.prefix (.ready r receipt')),prefixReg.put (none,none),f1⟩ := by
    simp [TM2.step,machine,TM2.stepAux,hpush]
  exact ⟨1+n+1,by omega,ticks_join (ticks_join (ticks_one enter) F) (ticks_one exit)⟩

open Patience.TourOracle

private theorem later_disjoint (r : Result) (k l : Fin 3)
    (p q : RecipeTourTraceTM2.Bank × RecipeTourTraceTM2.Bank)
    (hk : RecipeTourTraceTM2.recordOwnerAt r k=some p)
    (hl : RecipeTourTraceTM2.recordOwnerAt r l=some q) (hkl : k.val<l.val) :
    [p.1,p.2].Disjoint [q.1,q.2] := by
  obtain ⟨hp,ep⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hq,eq⟩ := List.getElem?_eq_some_iff.mp hl
  have H := (List.nodup_flatMap.mp (RecipeTourTraceTM2.recordOwners_distinct r)).2
  have D := List.pairwise_iff_getElem.mp H k.val l.val hp hq hkl
  rw [ep,eq] at D
  exact D

private theorem later_view (r : Result) (k l : Fin 3) (p : RecipeTranscriptPrefixTM2.Job)
    (s : RecipeTourTraceTM2.Stacks) (hk : RecipeTourTraceTM2.recordOwnerAt r k=some p.1)
    (hkl : k.val<l.val) :
    (RecipeTourTraceTM2.recordOwnerAt r l).map (RecipeTourTraceTM2.recordView (clearJob p s))=
      (RecipeTourTraceTM2.recordOwnerAt r l).map (RecipeTourTraceTM2.recordView s) := by
  cases hl : RecipeTourTraceTM2.recordOwnerAt r l with
  | none => rfl
  | some q =>
    have D:=List.disjoint_left.mp (later_disjoint r k l p.1 q hk hl hkl)
    have h11 : q.1≠p.1.1 := by intro e;exact D (by simp : p.1.1∈[p.1.1,p.1.2]) (by simp [←e])
    have h12 : q.1≠p.1.2 := by intro e;exact D (by simp : p.1.2∈[p.1.1,p.1.2]) (by simp [←e])
    have h21 : q.2≠p.1.1 := by intro e;exact D (by simp : p.1.1∈[p.1.1,p.1.2]) (by simp [←e])
    have h22 : q.2≠p.1.2 := by intro e;exact D (by simp : p.1.2∈[p.1.1,p.1.2]) (by simp [←e])
    simp [RecipeTourTraceTM2.recordView,clearJob,update_of_ne h11,update_of_ne h12,update_of_ne h21,update_of_ne h22]

def tapes (w : ℕ) (fs : List Factor) (n : ℕ) (k : Fin 3) : List Symbol :=
  if k.val<n then [] else TensorStreamMachine.prepared w fs
def residual (w n : ℕ) (k : Fin 3) (_b : Bool) : List Bool :=
  if k.val<n then bits w 0 else []

private theorem tapes_next (w : ℕ) (fs : List Factor) (k : Fin 3) :
    update (tapes w fs k.val) k []=tapes w fs (k.val+1) := by
  funext l
  by_cases h : l=k
  · subst l;simp [tapes]
  · have hne : l.val≠k.val := fun e=>h (Fin.ext e)
    have he : (l.val<k.val+1)=(l.val<k.val) := propext (by omega)
    simp [update_of_ne h,tapes,he]

private theorem residual_next (w : ℕ) (k : Fin 3) :
    setResidual k (bits w 0) (bits w 0) (residual w k.val)=residual w (k.val+1) := by
  funext l b
  by_cases h : l=k
  · subst l;simp [setResidual,residual]
  · have hne : l.val≠k.val := fun e=>h (Fin.ext e)
    have he : (l.val<k.val+1)=(l.val<k.val) := propext (by omega)
    simp [setResidual,update_of_ne h,residual,he]

noncomputable def loopPrice (u w : ℕ) (fs : List Factor) (n : ℕ) : ℕ :=
  n*(RecipePreparedQueryLoadMachine.price u w+PreparedTensorReadTM2.readPrice w fs+4)+2
noncomputable def readPrice (u w : ℕ) (fs : List Factor) : ℕ :=
  10*(TensorStreamMachine.prepared w fs).length+5+loopPrice u w fs 3

theorem encoded_loop {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (r : Result) (receipt : Receipt) (z : List Bool) (hz : z.length=w)
    (s : RecipeTourTraceTM2.Stacks) (xs : List Address)
    (hLen : receipt.count.val+xs.length=(RecipeTourTraceTM2.recordOwners r).length)
    (hPend : ∀ l : Fin 3,receipt.count.val≤l.val →
      (RecipeTourTraceTM2.recordOwnerAt r l).map (RecipeTourTraceTM2.recordView s)=
        (xs.map (RecipeTourFirstReadMachine.encode u))[l.val-receipt.count.val]?)
    (hBounds : RecipePreparedReadController.InBounds u fs xs)
    (v : RecipeTranscriptPrefixTM2.Register) :
    ∃ n≤loopPrice u w fs xs.length,∃ receipt' s' v',
      Ticks (TM2.step machine) n
        ⟨some (.prefix (.ready r receipt)),prefixReg.put v,
          owned (RecipeTranscriptPrefixTM2.owned z s (tapes w fs receipt.count.val) (residual w receipt.count.val))⟩
        ⟨some (.done receipt'),v',
          owned (RecipeTranscriptPrefixTM2.owned z s' (tapes w fs receipt'.count.val) (residual w receipt'.count.val))⟩ ∧
      receipt'.count.val=receipt.count.val+xs.length ∧
      receipt'.bits=receipt.bits++xs.map (answerAt (oracle fs)) := by
  induction xs generalizing receipt s v with
  | nil =>
    let S := RecipeTranscriptPrefixTM2.owned z s (tapes w fs receipt.count.val) (residual w receipt.count.val)
    have H := RecipeTranscriptPrefixTM2.route_empty r receipt v S (by simpa using hLen.ge)
    have H' := prefix_run (ticks_one H)
    exact ⟨2,by simp [loopPrice],receipt,s,prefixReg.put (RecipeTranscriptPrefixTM2.loadReg.put none),
      ticks_join H' (ticks_one rfl),by simp,by simp⟩
  | cons a as ih =>
    have hl := RecipeTourTraceTM2.recordOwners_length r
    have hc : receipt.count.val<3 := by simp only [List.length_cons] at hLen;omega
    let k : Fin 3 := ⟨receipt.count.val,hc⟩
    have hv := hPend k (by rfl)
    have hv' : (RecipeTourTraceTM2.recordOwnerAt r k).map (RecipeTourTraceTM2.recordView s)=
        some (RecipeTourFirstReadMachine.encode u a) := by simpa [k] using hv
    obtain ⟨p,hp⟩ : ∃ p,RecipeTourTraceTM2.recordOwnerAt r k=some p := by
      cases h : RecipeTourTraceTM2.recordOwnerAt r k with
      | none => simp [h] at hv'
      | some p => exact ⟨p,rfl⟩
    let job : RecipeTranscriptPrefixTM2.Job := ⟨p,RecipeTranscriptPrefixTM2.record_distinct r k p hp⟩
    have Hrec : RecipeTourTraceTM2.recordView s p=RecipeTourFirstReadMachine.encode u a := by
      rw [hp] at hv';exact Option.some.inj hv'
    obtain ⟨hi,hj,hI,hJ⟩ := hBounds a List.mem_cons_self
    have hr : s job.1.1=bits u a.1 := congrArg RecipeTourFirstReadMachine.Read.row Hrec
    have hc' : s job.1.2=bits u a.2 := congrArg RecipeTourFirstReadMachine.Read.column Hrec
    let bit := answerAt (oracle fs) a
    obtain ⟨receipt',hpush⟩ := RecipeReceiptFlags.Receipt.push_exists receipt bit hc
    have hbits := RecipeReceiptFlags.Receipt.push_bits hpush
    have hCount : receipt'.count.val=receipt.count.val+1 := by
      rw [RecipeReceiptFlags.Receipt.count_bits,hbits,List.length_append,
        ←RecipeReceiptFlags.Receipt.count_bits];rfl
    let t := tapes w fs k.val
    let res := residual w k.val
    have hT : t k=TensorStreamMachine.prepared w fs := by simp [t,tapes]
    have hR : ∀ b,res k b=[] := by intro b;simp [res,residual]
    obtain ⟨n,hn,v',H1⟩ := RecipeTranscriptPrefixTM2.encoded_load r receipt k job z hz s t res hr hc' hR hi hj rfl hp v
    have H1' := prefix_run H1
    obtain ⟨m,hm,H2⟩ := read_once hw fs hF ⟨a.1,hI⟩ ⟨a.2,hJ⟩ r receipt receipt' k z
      (clearJob job s) t (setResidual k (bits w a.1) (bits w a.2) res) hT
      (by simp [setResidual]) (by simp [setResidual]) hpush (prefixReg.put v')
    have H2' : Ticks (TM2.step machine) m
      ⟨some (.prefix (.loaded r receipt k)),prefixReg.put v',
        owned (RecipeTranscriptPrefixTM2.owned z (clearJob job s) t (setResidual k (bits w a.1) (bits w a.2) res))⟩
      ⟨some (.prefix (.ready r receipt')),prefixReg.put (none,none),
        owned (RecipeTranscriptPrefixTM2.owned z (clearJob job s)
          (tapes w fs receipt'.count.val) (residual w receipt'.count.val))⟩ := by
      have he : setResidual k (bits w 0) (bits w 0) (setResidual k (bits w a.1) (bits w a.2) res)=
          setResidual k (bits w 0) (bits w 0) res := by simp [setResidual,Function.update_idem]
      rw [he] at H2
      rw [tapes_next w fs k,residual_next w k] at H2
      rwa [hCount]
    have hPend' : ∀ l : Fin 3,receipt'.count.val≤l.val →
      (RecipeTourTraceTM2.recordOwnerAt r l).map (RecipeTourTraceTM2.recordView (clearJob job s))=
        (as.map (RecipeTourFirstReadMachine.encode u))[l.val-receipt'.count.val]? := by
      intro l h
      have hk' : k.val<l.val := by change receipt.count.val<l.val;omega
      rw [later_view r k l job s hp hk',hPend l (by omega)]
      have ee : l.val-receipt.count.val=l.val-receipt'.count.val+1 := by omega
      rw [ee,List.map_cons,List.getElem?_cons_succ]
    obtain ⟨l,hl,out,s',vOut,H3,hcOut,hbOut⟩ := ih receipt' (clearJob job s)
      (by simp only [List.length_cons] at hLen;omega) hPend'
      (fun b hb=>hBounds b (List.mem_cons_of_mem _ hb)) (none,none)
    refine ⟨n+m+l,?_,out,s',vOut,ticks_join (ticks_join H1' H2') H3,?_,?_⟩
    · simp only [loopPrice,List.length_cons,Nat.add_mul,Nat.one_mul] at hl ⊢;omega
    · simp only [List.length_cons];omega
    · rw [hbOut,hbits,List.map_cons,List.append_assoc];rfl

theorem encoded_transcript {u w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (r : Result) (z : List Bool) (hz : z.length=w) (s : RecipeTourTraceTM2.Stacks) (xs : List Address)
    (h : RecipeTourTraceTM2.output r s=xs.map (RecipeTourFirstReadMachine.encode u))
    (hBounds : RecipePreparedReadController.InBounds u fs xs) :
    ∃ n≤readPrice u w fs,∃ receipt s' v,
      Ticks (TM2.step machine) n (initial r (TensorStreamMachine.prepared w fs) z s)
        ⟨some (.done receipt),v,owned (RecipeTranscriptPrefixTM2.owned z s'
          (tapes w fs receipt.count.val) (residual w receipt.count.val))⟩ ∧
      receipt.count.val=xs.length ∧ receipt.bits=xs.map (answerAt (oracle fs)) := by
  let t := TensorStreamMachine.prepared w fs
  obtain ⟨n,hn,v,H1⟩ := RecipeTranscriptPrefixTM2.encoded_copy r t z s
  have H1' := prefix_run H1
  have hLen : xs.length=(RecipeTourTraceTM2.recordOwners r).length := by
    have e := congrArg List.length ((RecipeTourTraceTM2.recordOwners_view r s).trans h)
    simpa using e.symm
  have hPend : ∀ l : Fin 3,(RecipeReceiptFlags.Receipt.nil.count).val≤l.val →
      (RecipeTourTraceTM2.recordOwnerAt r l).map (RecipeTourTraceTM2.recordView s)=
        (xs.map (RecipeTourFirstReadMachine.encode u))[l.val-(RecipeReceiptFlags.Receipt.nil.count).val]? := by
    intro l _
    change _=(xs.map (RecipeTourFirstReadMachine.encode u))[l.val-0]?
    rw [Nat.sub_zero,RecipeTourTraceTM2.recordOwnerAt_view,h]
  obtain ⟨m,hm,receipt,s',v',H2,hc,hb⟩ := encoded_loop hw fs hF r .nil z hz s xs
    (by change 0+xs.length=_;simpa using hLen) hPend hBounds v
  have H1'' : Ticks (TM2.step machine) n (initial r t z s)
        ⟨some (.prefix (.ready r .nil)),prefixReg.put v,
          owned (RecipeTranscriptPrefixTM2.owned z s (tapes w fs 0) (residual w 0))⟩ := by
    convert H1' using 2 <;> rfl
  refine ⟨n+m,?_,receipt,s',v',ticks_join H1'' H2,by change receipt.count.val=0+xs.length at hc;simpa using hc,by change receipt.bits=[]++_ at hb;simpa using hb⟩
  have hl : xs.length≤3 := hLen.le.trans (RecipeTourTraceTM2.recordOwners_length r)
  have hM : loopPrice u w fs xs.length≤loopPrice u w fs 3 := by unfold loopPrice;gcongr
  unfold readPrice
  change n+m≤10*t.length+5+loopPrice u w fs 3
  omega

end Patience.Orders.Query.RecipeTranscriptTM2
