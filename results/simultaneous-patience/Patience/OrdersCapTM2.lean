module
public import Patience.OrdersCapPrefixTM2
public import Patience.OrdersCapPostTM2
public import Patience.OrdersCapMachine

/-! Standard full cap machine. The final sqrt flags select the actual
winning root as the narrowing input. The width count is the original
unary width bank. No data copying or resets occur at the handoff. -/
@[expose] public section
namespace Patience.Orders.Query.CapTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler
abbrev Register := CapPrefixTM2.Register
abbrev Flags := SqrtLoopTM2.Flags
inductive Bank | front (b : CapPrefixTM2.Bank) | post (b : CapPostTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .front b => CapPrefixTM2.Alphabet b
  | .post b => CapPostTM2.Alphabet b
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
instance alphFinite : ∀ b : Bank, Fintype (Alphabet b)
  | .front b => inferInstanceAs (Fintype (CapPrefixTM2.Alphabet b))
  | .post b => inferInstanceAs (Fintype (CapPostTM2.Alphabet b))
inductive Phase | front (p : CapPrefixTM2.Phase) | post (g : Flags) (p : CapPostTM2.Phase) | done (g : Flags) | bad
instance : Finite Phase := by
  let f : Phase → CapPrefixTM2.Phase ⊕ ((Flags × CapPostTM2.Phase) ⊕ (Flags ⊕ Unit))
    | .front p => .inl p
    | .post g p => .inr (.inl (g,p))
    | .done g => .inr (.inr (.inl g))
    | .bad => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.front (.pre (.width (.scan,3)))⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def prefixLayout : Layout CapPrefixTM2.Alphabet Alphabet :=
  ⟨⟨Bank.front,fun _ _ h=>Bank.front.inj h⟩,fun _=>Equiv.refl _⟩

def postSlot (g : Flags) : CapPostTM2.Bank → Bank
  | .root => .front (.sqrt (.loop (SqrtLoopTM2.rootSlot g.1)))
  | .widthCount => .front (.pre .widthCount)
  | b => .post b

def postLayout (g : Flags) : Layout CapPostTM2.Alphabet Alphabet :=
  ⟨⟨postSlot g,by
     intro x y h; cases x <;> cases y <;> simp_all [postSlot]⟩,
    fun b=>by
      cases b <;> first | exact Equiv.refl _ | (rcases g with ⟨q,h⟩; cases q <;> exact Equiv.refl _)⟩

def machine : Phase → Stmt
  | .front (.sqrt (.loop (.done g))) => .goto (fun _ => .post g (.narrow .read))
  | .front p => relocate prefixLayout Phase.front (fun _ => .bad) (CapPrefixTM2.machine p)
  | .post g p => relocate (postLayout g) (Phase.post g) (fun _ => .done g) (CapPostTM2.machine p)
  | .done _ | .bad => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | front p =>
    cases p with
    | pre p => simp only [machine,relocate_calls]; exact CapPrefixTM2.stack_calls (.pre p)
    | sqrt p => cases p with
      | init p => simp only [machine,relocate_calls]; exact CapPrefixTM2.stack_calls (.sqrt (.init p))
      | loop p => cases p <;> first | (simp only [machine,relocate_calls]; exact CapPrefixTM2.stack_calls _) | exact Nat.zero_le _
  | post g p => simp only [machine,relocate_calls]; exact (CapPostTM2.stack_calls p).trans (by decide)
  | done _ | bad => exact Nat.zero_le _

def lifted (p : CapPrefixTM2.Stacks) : Stacks
 | .front b => p b
 | .post _ => []

def input (xs : List Bool) (v : Register) : Cfg :=
  ⟨some (.front (.pre (.width (.scan,3)))),v,lifted (CapPrefixTM2.input xs v).stk⟩

private theorem prefix_code (q : CapPrefixTM2.Phase) (v : Register) (s : CapPrefixTM2.Stacks)
    (u : CapPrefixTM2.Cfg) (h : TM2.step CapPrefixTM2.machine ⟨some q,v,s⟩=some u)
    (hu : u.l≠none) :
    machine (.front q)=relocate prefixLayout Phase.front (fun _ => .bad) (CapPrefixTM2.machine q) := by
  cases q with
  | pre _ => rfl
  | sqrt p => cases p with
    | init _ => rfl
    | loop p =>
      cases p <;> try rfl
      change some (⟨none,v,s⟩ : CapPrefixTM2.Cfg)=some u at h
      cases h
      exact False.elim (hu rfl)

private theorem lifted_project (s : CapPrefixTM2.Stacks) :
    project prefixLayout (lifted s)=s := by
  funext b
  change List.map id _ = _
  rw [List.map_id_fun]
  rfl

private theorem lifted_exact (s t : Stacks) (hP : project prefixLayout s=project prefixLayout t)
    (hF : ∀ j, (∀ k,j≠prefixLayout.slot k) → s j=t j) : s=t := by
  funext j
  cases j with
  | front b => exact (List.map_injective_iff.mpr (prefixLayout.symbols b).symm.injective) (congrFun hP b)
  | post b => exact hF _ (fun k e => by cases e)

def price (ell : ℕ) := CapPreTM2.price ell+RawSqrtMachine.price (ell+3)+1+CapPostTM2.price (ell+3)

/-- Every data word is genuinely computed by the actual linked standard
controller; the fixed out bank gives the exact source cap. -/
theorem physical_cap {ell T : ℕ} (ht : T<2^ell) (v : Register) :
    let w:=ell+3
    let a:=4*(T-3)+1
    ∃ k≤price ell, ∃ g : Flags, ∃ z : Register, ∃ s : Stacks,
      Ticks (TM2.step machine) k (input (bits ell T) v) ⟨some (.done g),z,s⟩ ∧
      project (postLayout g) s=CapPostTM2.owned (CapPostTM2.completed w a.sqrt) ∧
      s (.post .out)=bits w (Query.cap T) := by
  dsimp only
  let w:=ell+3
  let a:=4*(T-3)+1
  have hp : 0<2^ell := by positivity
  have hw : 2^w=2^ell*8 := by unfold w; rw [pow_add]; rfl
  have ha : a<2^w := by unfold a; omega
  have hr : a.sqrt<2^w := (Nat.sqrt_le_self a).trans_lt ha
  have h2 : 2<2^w := by omega
  obtain ⟨k,hk,g,z,h⟩ := CapPrefixTM2.physical_prefix ht v
  let p := CapPrefixTM2.owned (CapPreTM2.completed w T)
    (RawSqrtTM2.owned [] (SqrtLoopTM2.owned g (bits (sqrtWidth w) a)
      (bits (sqrtWidth w) a.sqrt) (bits (sqrtWidth w) 0) [] [] []))
  let t := lifted p
  have hR : Related prefixLayout Phase.front (fun _ => .bad)
      (CapPrefixTM2.input (bits ell T) v) (input (bits ell T) v) :=
    ⟨rfl,rfl,lifted_project _⟩
  obtain ⟨d,hD,hP,hF⟩ := relocate_active prefixLayout Phase.front (fun _ => .bad)
      CapPrefixTM2.machine machine prefix_code h (by simp) hR
  have hS : d.stk=t := by
    apply lifted_exact _ _ (hP.2.2.trans (lifted_project _).symm)
    intro j hj
    refine (hF j hj).trans ?_
    cases j with
    | front b => exact False.elim (hj b rfl)
    | post b => rfl
  have hD' : d=⟨some (.front (.sqrt (.loop (.done g)))),z,t⟩ := by
    rcases d with ⟨pc,r,st⟩
    obtain ⟨he,hv,_⟩ := hP
    change pc=some (.front (.sqrt (.loop (.done g)))) at he
    change r=z at hv
    change st=t at hS
    subst pc; subst r; subst st; rfl
  rw [hD'] at hD
  have hSwitch : Ticks (TM2.step machine) 1
      ⟨some (.front (.sqrt (.loop (.done g)))),z,t⟩
      ⟨some (.post g (.narrow .read)),z,t⟩ := ticks_one rfl
  obtain ⟨l,hl,z',h'⟩ := CapPostTM2.encoded_post h2 hr z
  have hRel : Related (postLayout g) (Phase.post g) (fun _=>.done g)
      (CapPostTM2.input (bits (sqrtWidth w) a.sqrt) (List.replicate w ()) z)
      ⟨some (.post g (.narrow .read)),z,t⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rcases g with ⟨q,r⟩
    cases q <;> cases r <;> cases b <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; first | rfl | (rename_i b; cases b <;> rfl))
  obtain ⟨s,hRun,hProj,hFrame⟩ := halt_to_next (postLayout g) (Phase.post g) (fun _=>.done g)
      CapPostTM2.machine machine (fun _=>rfl) h' hRel
  have ho := congrFun hProj CapPostTM2.Bank.out
  change List.map id (s (.post .out))=bits w ((a.sqrt-1)/2) at ho
  rw [List.map_id_fun] at ho
  refine ⟨k+1+l,?_,g,z',s,ticks_join (ticks_join hD hSwitch) hRun,hProj,ho⟩
  unfold price
  have hsum := Nat.add_le_add (Nat.add_le_add_right hk 1) hl
  exact hsum

end Patience.Orders.Query.CapTM2
