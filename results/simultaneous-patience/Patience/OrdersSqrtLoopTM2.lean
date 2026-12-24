module
public import Patience.OrdersSqrtLoopMachine
public import Patience.OrdersSqrtTrialTM2
public import Patience.OrdersSqrtRearmTM2
public import Patience.OrdersStackActiveLinker

/-! Standard variable-length sqrt loop with two physical root owners
and two onehot owners. Only finite flags select surviving banks. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtLoopTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler

abbrev T := SqrtTrialTM2.Phase
abbrev R := SqrtRearmTM2.Phase
abbrev Register := SqrtTrialTM2.Register
abbrev Flags := Bool × Bool

inductive Bank
  | radicand | root0 | root1 | hot0 | hot1 | todo | square
  | trial (b : SqrtTrialTM2.Bank) | rearScratch
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .todo => Unit
  | _ => Bool
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
instance alphFinite : ∀ b : Bank, Fintype (Alphabet b)
  | .todo => inferInstanceAs (Fintype Unit)
  | .radicand | .root0 | .root1 | .hot0 | .hot1 | .square | .trial _ | .rearScratch =>
    inferInstanceAs (Fintype Bool)

inductive Phase
  | ready (f : Flags)
  | trial (f : Flags) (p : T)
  | rearm (f : Flags) (accept : Bool) (p : R)
  | done (f : Flags)
  | bad
instance : Finite Phase := by
  let f : Phase → Flags ⊕ ((Flags × T) ⊕ ((Flags × Bool × R) ⊕ (Flags ⊕ Unit)))
    | .ready f => .inl f
    | .trial f p => .inr (.inl (f,p))
    | .rearm f b p => .inr (.inr (.inl (f,b,p)))
    | .done f => .inr (.inr (.inr (.inl f)))
    | .bad => .inr (.inr (.inr (.inr ())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.ready (false,false)⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def rootSlot (b : Bool) : Bank := if b then .root1 else .root0
def hotSlot (b : Bool) : Bank := if b then .hot1 else .hot0

def nextFlags (f : Flags) (ok : Bool) : Flags :=
  (if ok then !f.1 else f.1,!f.2)

def trialSlot (f : Flags) : SqrtTrialTM2.Bank → Bank
  | .radicand => .radicand
  | .oldRoot => rootSlot f.1
  | .hot => hotSlot f.2
  | .candidate => rootSlot (!f.1)
  | .square => .square
  | b => .trial b

def trialLayout (f : Flags) : Layout SqrtTrialTM2.Alphabet Alphabet :=
  ⟨⟨trialSlot f,by
    obtain ⟨a,h⟩ := f
    intro x y he
    cases a <;> cases h <;> cases x <;> cases y <;> simp_all [trialSlot,rootSlot,hotSlot]⟩,
    fun k => by
      obtain ⟨a,h⟩ := f
      cases a <;> cases h <;> cases k <;> exact Equiv.refl Bool⟩

def rearmSlot (f : Flags) (ok : Bool) : SqrtRearmTM2.Bank → Bank
  | .radicand => .radicand
  | .root => rootSlot (nextFlags f ok).1
  | .junk => rootSlot (!(nextFlags f ok).1)
  | .square => .square
  | .hot => hotSlot f.2
  | .scratch => .rearScratch
  | .nextHot => hotSlot (!f.2)

def rearmLayout (f : Flags) (ok : Bool) : Layout SqrtRearmTM2.Alphabet Alphabet :=
  ⟨⟨rearmSlot f ok,by
    obtain ⟨a,h⟩ := f
    intro x y he
    cases a <;> cases h <;> cases ok <;> cases x <;> cases y <;>
      simp_all [rearmSlot,rootSlot,hotSlot,nextFlags]⟩,
    fun k => by
      obtain ⟨a,h⟩ := f
      cases a <;> cases h <;> cases ok <;> cases k <;> exact Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .ready f => .pop .todo (fun _ x => x.map (fun _ => true)) (.goto (fun
      | none => .done f | some _ => .trial f (.packet ⟨.left,false⟩)))
  | .trial f (.done ok) => .goto (fun _ => .rearm f ok .clearRoot)
  | .trial f p => relocate (trialLayout f) (Phase.trial f) (fun _ => .bad) (SqrtTrialTM2.machine p)
  | .rearm f ok p => relocate (rearmLayout f ok) (Phase.rearm f ok)
      (fun _ => .ready (nextFlags f ok)) (SqrtRearmTM2.machine p)
  | .done _ | .bad => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | ready f => exact le_rfl
  | trial f p => cases p <;> first | (simp only [machine,relocate_calls]; exact SqrtTrialTM2.stack_calls _) | exact Nat.zero_le _
  | rearm f b p => rw [machine,relocate_calls]; exact SqrtRearmTM2.stack_calls p
  | done _ | bad => exact Nat.zero_le _

/-- Only the two selected root/hot banks contain those data;
the other root may hold the current trial candidate until rearming. -/
def owned (f : Flags) (a r h candidate square : List Bool) (todo : List Unit) : Stacks
  | .radicand => a
  | .root0 => if f.1 then candidate else r
  | .root1 => if f.1 then r else candidate
  | .hot0 => if f.2 then [] else h
  | .hot1 => if f.2 then h else []
  | .todo => todo
  | .square => square
  | .trial _ | .rearScratch => []

private theorem trial_code (f : Flags) (p : T) (v : Register) (s : SqrtTrialTM2.Stacks)
    (u : SqrtTrialTM2.Cfg) (h : TM2.step SqrtTrialTM2.machine ⟨some p,v,s⟩=some u)
    (hu : u.l≠none) :
    machine (.trial f p)=relocate (trialLayout f) (Phase.trial f) (fun _ => .bad) (SqrtTrialTM2.machine p) := by
  cases p <;> try rfl
  rename_i b
  have h0 : TM2.step SqrtTrialTM2.machine ⟨some (.done b),v,s⟩=some ⟨none,v,s⟩ := rfl
  rw [h0] at h
  cases h
  exact False.elim (hu rfl)

private theorem frame_eq {B : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (s t : Stacks) (hP : project e s=project e t)
    (hF : ∀ j, (∀ k, j≠e.slot k) → s j=t j) : s=t := by
  funext j
  by_cases hm : ∃ k, j=e.slot k
  · obtain ⟨k,rfl⟩ := hm
    exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hP k)
  · exact hF _ (fun k hk => hm ⟨k,hk⟩)


/-- One actual source trial on the current and spare root owners. -/
theorem trial_round {w a r n : ℕ} (hb : r+2^n<2^w)
    (hs : (r+2^n)*(r+2^n)<2^w) (v : Register) (f : Flags) (ts : List Unit) :
    let b := r+2^n
    let ok := (conditional w a (b*b)).1.2
    ∃ k≤20*w^2+49*w+20, Ticks (TM2.step machine) k
      ⟨some (.trial f (.packet ⟨.left,false⟩)),v,
        owned f (bits w a) (bits w r) (bits w (2^n)) [] [] ts⟩
      ⟨some (.trial f (.done ok)),some ok,
        owned f (bits w a) (bits w r) (bits w (2^n)) (bits w b) (bits w (b*b)) ts⟩ := by
  dsimp only
  let b := r+2^n
  let ok := (conditional w a (b*b)).1.2
  let s := owned f (bits w a) (bits w r) (bits w (2^n)) [] [] ts
  let t := owned f (bits w a) (bits w r) (bits w (2^n)) (bits w b) (bits w (b*b)) ts
  obtain ⟨k,hk,h⟩ := SqrtTrialTM2.physical_trial (a:=a) hb hs v
  have p : project (trialLayout f) s = SqrtTrialTM2.owned
      {radicand:=bits w a,oldRoot:=bits w r,hot:=bits w (2^n)} := by
    funext k
    rcases f with ⟨rootSide,hotSide⟩
    cases rootSide <;> cases hotSide <;> cases k <;>
      simp [s,project,trialLayout,trialSlot,owned,rootSlot,hotSlot,SqrtTrialTM2.owned]
    all_goals (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  have p' : project (trialLayout f) t = SqrtTrialTM2.owned
      {radicand:=bits w a,oldRoot:=bits w r,hot:=bits w (2^n),candidate:=bits w b,square:=bits w (b*b)} := by
    funext k
    rcases f with ⟨rootSide,hotSide⟩
    cases rootSide <;> cases hotSide <;> cases k <;>
      simp [t,project,trialLayout,trialSlot,owned,rootSlot,hotSlot,SqrtTrialTM2.owned]
    all_goals (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  let x : Cfg := ⟨some (.trial f (.packet ⟨.left,false⟩)),v,s⟩
  have hR : Related (trialLayout f) (Phase.trial f) (fun _ => .bad)
      ⟨some (.packet ⟨.left,false⟩),v,project (trialLayout f) s⟩ x := ⟨rfl,rfl,rfl⟩
  have h' : Ticks (TM2.step SqrtTrialTM2.machine) k
      ⟨some (.packet ⟨.left,false⟩),v,project (trialLayout f) s⟩
      ⟨some (.done ok),some ok,project (trialLayout f) t⟩ := by
    rw [p,p']
    exact h
  obtain ⟨z,hRun,hRel,hFrame⟩ := relocate_active (trialLayout f) (Phase.trial f)
    (fun _ => .bad) SqrtTrialTM2.machine machine (trial_code f) h' (by simp) hR
  obtain ⟨hL,hV,hP⟩ := hRel
  have hzS : z.stk=t := by
    apply frame_eq (trialLayout f) _ _ hP
    intro j hj
    refine (hFrame j hj).trans ?_
    rcases f with ⟨rootSide,hotSide⟩
    cases rootSide <;> cases hotSide <;> cases j <;>
      (first | rfl | exact False.elim (hj .candidate rfl) | exact False.elim (hj .square rfl))
  have hz : z=⟨some (.trial f (.done ok)),some ok,t⟩ := by
    rcases z with ⟨l,r,stk⟩
    simp only [Label] at hL
    congr
  exact ⟨k,hk,by rw [hz] at hRun; exact hRun⟩

/-- Clear the unchosen physical root and old square, then shift the
hot word to the opposite hot bank. The new finite flags identify
exact surviving physical owners. -/
theorem rearm_round {w a r hot candidate sq : ℕ} (hw : 0<w) (hh : hot<2^w)
    (f : Flags) (ok : Bool) (v : Register) (ts : List Unit) :
    let root := if ok then candidate else r
    ∃ k≤6*w+3, ∃ z, Ticks (TM2.step machine) k
      ⟨some (.rearm f ok .clearRoot),v,
        owned f (bits w a) (bits w r) (bits w hot) (bits w candidate) (bits w sq) ts⟩
      ⟨some (.ready (nextFlags f ok)),z,
        owned (nextFlags f ok) (bits w a) (bits w root) (bits w (hot/2)) [] [] ts⟩ := by
  dsimp only
  let root := if ok then candidate else r
  let s := owned f (bits w a) (bits w r) (bits w hot) (bits w candidate) (bits w sq) ts
  let t := owned (nextFlags f ok) (bits w a) (bits w root) (bits w (hot/2)) [] [] ts
  obtain ⟨k,hk,z,h⟩ := SqrtRearmTM2.physical_rearm (a:=a) (r:=r) (candidate:=candidate)
    (square:=sq) hw hh ok v
  have p : project (rearmLayout f ok) s =
      SqrtRearmTM2.bank (SqrtRearmMachine.start (bits w a) (bits w r) (bits w hot)
        (bits w candidate) (bits w sq) ok) := by
    funext k
    rcases f with ⟨rootSide,hotSide⟩
    cases rootSide <;> cases hotSide <;> cases ok <;> cases k <;>
      simp [s,project,rearmLayout,rearmSlot,owned,rootSlot,hotSlot,nextFlags,SqrtRearmTM2.bank,SqrtRearmMachine.start]
    all_goals (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  have p' : project (rearmLayout f ok) t =
      SqrtRearmTM2.bank ⟨.done,bits w a,bits w root,[],[],[],[],bits w (hot/2)⟩ := by
    funext k
    rcases f with ⟨rootSide,hotSide⟩
    cases rootSide <;> cases hotSide <;> cases ok <;> cases k <;>
      simp [t,project,rearmLayout,rearmSlot,owned,rootSlot,hotSlot,nextFlags,SqrtRearmTM2.bank,root]
    all_goals (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  let x : Cfg := ⟨some (.rearm f ok .clearRoot),v,s⟩
  have hR : Related (rearmLayout f ok) (Phase.rearm f ok) (fun _ => .ready (nextFlags f ok))
      ⟨some .clearRoot,v,project (rearmLayout f ok) s⟩ x := ⟨rfl,rfl,rfl⟩
  have h' : Ticks (TM2.step SqrtRearmTM2.machine) k
      ⟨some .clearRoot,v,project (rearmLayout f ok) s⟩ ⟨none,z,project (rearmLayout f ok) t⟩ := by
    rw [p,p']
    cases ok <;> exact h
  obtain ⟨d,hRun,hProj,hFrame⟩ := halt_to_next (rearmLayout f ok) (Phase.rearm f ok)
    (fun _ => .ready (nextFlags f ok)) SqrtRearmTM2.machine machine (fun _ => rfl) h' hR
  have hS : d=t := by
    apply frame_eq (rearmLayout f ok) _ _ hProj
    intro j hj
    refine (hFrame j hj).trans ?_
    rcases f with ⟨rootSide,hotSide⟩
    cases rootSide <;> cases hotSide <;> cases ok <;> cases j <;>
      (first | rfl | exact False.elim (hj .junk rfl) | exact False.elim (hj .hot rfl) | exact False.elim (hj .nextHot rfl) | exact False.elim (hj .square rfl))
  exact ⟨k,hk,z,by rw [hS] at hRun; exact hRun⟩

/-- The actual next bit iteration pops one real unary token and
uses a physical trial and rearm, retaining the selected owner in flags. -/
theorem physical_iter {w a r n : ℕ} (hw : 0<w) (hb : r+2^n<2^w)
    (hs : (r+2^n)^2<2^w) (ts : List Unit) (f : Flags) (v : Register) :
    let ok := (conditional w a ((r+2^n)*(r+2^n))).1.2
    ∃ k≤SqrtLoopMachine.localPrice w, ∃ z, Ticks (TM2.step machine) k
      ⟨some (.ready f),v,owned f (bits w a) (bits w r) (bits w (SqrtLoopMachine.hot (n+1))) [] [] (()::ts)⟩
      ⟨some (.ready (nextFlags f ok)),z,
        owned (nextFlags f ok) (bits w a) (bits w (SqrtTrialMachine.nextRoot w a r n))
          (bits w (SqrtLoopMachine.hot n)) [] [] ts⟩ := by
  dsimp only
  let b := r+2^n
  let ok := (conditional w a (b*b)).1.2
  have hs' : b*b<2^w := by simpa only [b,pow_two] using hs
  have hh : 2^n<2^w := by omega
  have hroot : (if ok then b else r)=SqrtTrialMachine.nextRoot w a r n := by
    simp only [SqrtTrialMachine.nextRoot,plus_spec hb,mulW_spec hb hb hs',ok,b]
  have go : Ticks (TM2.step machine) 1
      ⟨some (.ready f),v,owned f (bits w a) (bits w r) (bits w (2^n)) [] [] (()::ts)⟩
      ⟨some (.trial f (.packet ⟨.left,false⟩)),some true,owned f (bits w a) (bits w r) (bits w (2^n)) [] [] ts⟩ := by
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux,owned,List.head?_cons,List.tail_cons,Option.map_some]
    congr 2
    funext k
    cases k <;> simp [owned]
  obtain ⟨k,hk,p⟩ := trial_round (a:=a) hb hs' (some true) f ts
  obtain ⟨l,hl,z,q⟩ := rearm_round (a:=a) (r:=r) (candidate:=b) (sq:=b*b) hw hh f ok (some ok) ts
  rw [hroot] at q
  have hShift : 2^n/2=SqrtLoopMachine.hot n := SqrtLoopMachine.hot_shift n
  rw [hShift] at q
  have e : Ticks (TM2.step machine) 1
      ⟨some (.trial f (.done ok)),some ok,owned f (bits w a) (bits w r) (bits w (2^n)) (bits w b) (bits w (b*b)) ts⟩
      ⟨some (.rearm f ok .clearRoot),some ok,owned f (bits w a) (bits w r) (bits w (2^n)) (bits w b) (bits w (b*b)) ts⟩ :=
    ticks_one rfl
  exact ⟨1+k+1+l,by unfold SqrtLoopMachine.localPrice; omega,z,ticks_join (ticks_join (ticks_join go p) e) q⟩


/-- One actual finite loop per unary token; the source's verified range
invariant and exact sqrtScan recurrence are used without alteration. -/
theorem physical_scan {w a n r : ℕ} (hw : 0<w) (ha : a<2^w)
    (hf : r+2^n≤2^(w/2)) (hl : r≤a.sqrt) (hu : a.sqrt<r+2^n)
    (f : Flags) (v : Register) :
    ∃ k≤n*SqrtLoopMachine.localPrice w+1, ∃ g : Flags, ∃ z : Register,
      Ticks (TM2.step machine) k
        ⟨some (.ready f),v,owned f (bits w a) (bits w r) (bits w (SqrtLoopMachine.hot n)) [] []
          (List.replicate n ())⟩
        ⟨some (.done g),z,owned g (bits w a) (bits w (sqrtScan w a n r).1) (bits w 0) [] [] []⟩ := by
  induction n generalizing r f v with
  | zero =>
    have h : Ticks (TM2.step machine) 1
        ⟨some (.ready f),v,owned f (bits w a) (bits w r) (bits w 0) [] [] []⟩
        ⟨some (.done f),none,owned f (bits w a) (bits w r) (bits w 0) [] [] []⟩ := by
      apply ticks_one
      simp only [TM2.step,machine,TM2.stepAux,owned,List.head?_nil,List.tail_nil,Option.map_none]
      congr 2
      funext k
      cases k <;> simp [owned]
    exact ⟨1,by simp,f,none,by simpa only [List.replicate_zero,SqrtLoopMachine.hot,sqrtScan] using h⟩
  | succ n ih =>
    obtain ⟨hb,hs,hf',hl',hu'⟩ := SqrtLoopMachine.trial_preserves_source_range ha hf hl hu
    obtain ⟨k,hk,z,h⟩ := physical_iter (a:=a) hw hb hs (List.replicate n ()) f v
    let ok := (conditional w a ((r+2^n)*(r+2^n))).1.2
    obtain ⟨l,hl'',g,z',h'⟩ := ih hf' hl' hu' (nextFlags f ok) z
    refine ⟨k+l,?_,g,z',?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [SqrtTrialMachine.exact_source_sqrtSucc]
      simpa only [List.replicate_succ] using ticks_join h h'

/-- The entire checked integer root scan from the actual padded source
initializer banks, returning the physical winning root and hot flags. -/
theorem physical_sqrtRun {ell a : ℕ} (ha : a<2^ell) (f : Flags) (v : Register) :
    let w := sqrtWidth ell
    ∃ k≤ell*SqrtLoopMachine.localPrice w+1, ∃ g : Flags, ∃ z : Register,
      Ticks (TM2.step machine) k
        ⟨some (.ready f),v,owned f (bits w a) (bits w 0) (bits w (SqrtLoopMachine.hot ell))
          [] [] (List.replicate ell ())⟩
        ⟨some (.done g),z,owned g (bits w a) (bits w a.sqrt) (bits w 0) [] [] []⟩ := by
  dsimp only
  let w := sqrtWidth ell
  have hw : 0<w := by unfold w sqrtWidth; omega
  have hwidth : w/2=ell := by unfold w sqrtWidth; omega
  have ha' : a<2^w := ha.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w sqrtWidth; omega))
  have hf : 0+2^ell≤2^(w/2) := by simp [hwidth]
  have hu : a.sqrt<0+2^ell := by simpa only [Nat.zero_add] using (Nat.sqrt_le_self a).trans_lt ha
  have h := physical_scan hw ha' hf (Nat.zero_le _) hu f v
  change ∃ k≤ell*SqrtLoopMachine.localPrice w+1, ∃ g z, Ticks (TM2.step machine) k
      ⟨some (.ready f),v,owned f (bits w a) (bits w 0) (bits w (SqrtLoopMachine.hot ell))
        [] [] (List.replicate ell ())⟩
      ⟨some (.done g),z,owned g (bits w a) (bits w (sqrtRun ell a).1) (bits w 0) [] [] []⟩ at h
  rwa [sqrtRun_spec ha] at h

end Patience.Orders.Query.SqrtLoopTM2
