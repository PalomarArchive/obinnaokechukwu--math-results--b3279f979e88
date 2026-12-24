module
public import Patience.OrdersCapPreTM2
public import Patience.OrdersRawSqrtTM2

/-! Physical linkage of the cap's pre-root and entire square-root stages.
The argument bank is shared; all other pre-root data is framed. -/
@[expose] public section
namespace Patience.Orders.Query.CapPrefixTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler

abbrev Register := RawSqrtTM2.Register
inductive Bank | pre (b : CapPreTM2.Bank) | sqrt (b : RawSqrtTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .pre b => CapPreTM2.Alphabet b
  | .sqrt b => RawSqrtTM2.Alphabet b
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
instance alphFinite : ∀ b : Bank, Fintype (Alphabet b)
  | .pre b => inferInstanceAs (Fintype (CapPreTM2.Alphabet b))
  | .sqrt b => inferInstanceAs (Fintype (RawSqrtTM2.Alphabet b))
inductive Phase | pre (p : CapPreTM2.Phase) | sqrt (p : RawSqrtTM2.Phase)
instance : Finite Phase := by
  let f : Phase → CapPreTM2.Phase ⊕ RawSqrtTM2.Phase
    | .pre p => .inl p
    | .sqrt p => .inr p
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.pre (.width (.scan,3))⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def preLayout : Layout CapPreTM2.Alphabet Alphabet :=
  ⟨⟨Bank.pre,fun _ _ h => Bank.pre.inj h⟩,fun _ => Equiv.refl _⟩
def sqrtSlot : RawSqrtTM2.Bank → Bank
  | .raw => .pre .arg
  | b => .sqrt b
def sqrtLayout : Layout RawSqrtTM2.Alphabet Alphabet :=
  ⟨⟨sqrtSlot,by intro x y h; cases x <;> cases y <;> simp_all [sqrtSlot]⟩,
    fun b => by cases b <;> exact Equiv.refl _⟩

def machine : Phase → Stmt
  | .pre p => relocate preLayout Phase.pre (fun _ => .sqrt (.init .take)) (CapPreTM2.machine p)
  | .sqrt (.loop (.done _)) => .halt
  | .sqrt p => relocate sqrtLayout Phase.sqrt (fun _ => .sqrt (.loop .bad)) (RawSqrtTM2.machine p)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | pre p => rw [machine,relocate_calls]; exact (CapPreTM2.stack_calls p).trans (by decide)
  | sqrt p =>
    cases p with
    | init p => simp only [machine,relocate_calls]; exact RawSqrtTM2.stack_calls (.init p)
    | loop p => cases p <;> first | (simp only [machine,relocate_calls]; exact RawSqrtTM2.stack_calls _) | exact Nat.zero_le _

def owned (p : CapPreTM2.Values) (s : RawSqrtTM2.Stacks) : Stacks
  | .pre .arg => s .raw
  | .pre b => CapPreTM2.owned p b
  | .sqrt .raw => []
  | .sqrt b => s b

def input (xs : List Bool) (v : Register) : Cfg :=
  ⟨some (.pre (.width (.scan,3))),v,owned {raw:=xs} (fun _ => [])⟩

private theorem frame_eq {B : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (s t : Stacks) (hP : project e s=project e t)
    (hF : ∀ j, (∀ k, j≠e.slot k) → s j=t j) : s=t := by
  funext j
  by_cases hm : ∃ k, j=e.slot k
  · obtain ⟨k,rfl⟩ := hm
    exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hP k)
  · exact hF _ (fun k hk => hm ⟨k,hk⟩)

private theorem active_start' {K L V : Type} {Γ : K → Type}
    (child : L → TM2.Stmt Γ L V) [DecidableEq K]
    {n : ℕ} {a z : TM2.Cfg Γ L V} (h : Ticks (TM2.step child) n a z)
    (hz : z.l≠none) : a.l≠none := by
  cases h with
  | nil _ => exact hz
  | cons h _ =>
    intro hn
    rcases a with ⟨p,v,s⟩
    cases p <;> simp [TM2.step] at h hn

/-- Relocate an exact prefix. A code override need only agree on labels whose
actual transition can still reach the chosen active endpoint. -/
private theorem relocate_tail {K J L D V : Type} {Γ : K → Type} {Ω : J → Type}
    [DecidableEq K] [DecidableEq J]
    (e : Layout Γ Ω) (tag : L → D) (finish : V → D)
    (child : L → TM2.Stmt Γ L V) (parent : D → TM2.Stmt Ω D V)
    {z : TM2.Cfg Γ L V}
    (hCode : ∀ q v s u m, TM2.step child ⟨some q,v,s⟩=some u →
       Ticks (TM2.step child) m u z →
       parent (tag q)=relocate e tag finish (child q))
    {n : ℕ} {a : TM2.Cfg Γ L V}
    (h : Ticks (TM2.step child) n a z) (hz : z.l≠none)
    {b : TM2.Cfg Ω D V} (hb : Related e tag finish a b) :
    ∃ d, Ticks (TM2.step parent) n b d ∧ Related e tag finish z d ∧
      (∀ j, (∀ k, j≠e.slot k) → d.stk j=b.stk j) := by
  induction h generalizing b with
  | nil _ => exact ⟨b,.nil b,hb,fun _ _ => rfl⟩
  | @cons m a u z h hu ih =>
    rcases a with ⟨p,v,r⟩
    cases p with
    | none => cases h
    | some q =>
      rcases b with ⟨p',v',s⟩
      obtain ⟨hq,hv,hs⟩ := hb
      change p'=some (tag q) at hq
      change v'=v at hv
      change project e s=r at hs
      subst p'
      subst v'
      subst r
      have hqCode := hCode q v (project e s) u m h hu
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step parent ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,hqCode]
      have hRel := relocate_step e tag finish (child q) s v
      rw [hx] at hRel
      have hF (j : J) (hj : ∀ k, j≠e.slot k) : mid.stk j=s j :=
        relocate_frame e tag finish (child q) s v j hj
      obtain ⟨d,hD,hr,hF'⟩ := ih hCode hz hRel
      exact ⟨d,.cons hM hD,hr,fun j hj => (hF' j hj).trans (hF j hj)⟩

private theorem raw_bad_still {n : ℕ} {s : RawSqrtTM2.Stacks} {v : Register}
    {z : RawSqrtTM2.Cfg}
    (h : Ticks (TM2.step RawSqrtTM2.machine) n ⟨some (.loop .bad),v,s⟩ z) :
    z.l=some (.loop .bad) := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | cons he ht =>
      change some (⟨some (.loop .bad),v,s⟩ : RawSqrtTM2.Cfg)=some _ at he
      cases he
      exact ih ht

private theorem raw_code (g : SqrtLoopTM2.Flags) (v : Register) (t : RawSqrtTM2.Stacks)
    (q : RawSqrtTM2.Phase) (r : Register) (s : RawSqrtTM2.Stacks)
    (u : RawSqrtTM2.Cfg) (m : ℕ)
    (h : TM2.step RawSqrtTM2.machine ⟨some q,r,s⟩=some u)
    (ht : Ticks (TM2.step RawSqrtTM2.machine) m u ⟨some (.loop (.done g)),v,t⟩) :
    machine (.sqrt q)=relocate sqrtLayout Phase.sqrt (fun _ => .sqrt (.loop .bad)) (RawSqrtTM2.machine q) := by
  cases q with
  | init _ => rfl
  | loop p =>
    cases p <;> try rfl
    change some (⟨some (.loop .bad),r,s⟩ : RawSqrtTM2.Cfg)=some u at h
    cases h
    have he := raw_bad_still ht
    cases he

theorem physical_prefix {ell T : ℕ} (ht : T<2^ell) (v : Register) :
    let w:=ell+3
    let a:=4*(T-3)+1
    ∃ k≤CapPreTM2.price ell+RawSqrtMachine.price w, ∃ g : SqrtLoopTM2.Flags, ∃ z : Register,
      Ticks (TM2.step machine) k (input (bits ell T) v)
        ⟨some (.sqrt (.loop (.done g))),z,owned (CapPreTM2.completed w T)
            (RawSqrtTM2.owned [] (SqrtLoopTM2.owned g (bits (sqrtWidth w) a)
              (bits (sqrtWidth w) a.sqrt) (bits (sqrtWidth w) 0) [] [] []))⟩ := by
  dsimp only
  let w := ell+3
  let a := 4*(T-3)+1
  have hp : 0<2^ell := by positivity
  have hw : 2^w=2^ell*8 := by unfold w; rw [pow_add]; rfl
  have ha : a<2^w := by unfold a; omega
  let p := CapPreTM2.completed w T
  let s := owned p (RawSqrtTM2.owned (bits w a) (fun _ => []))
  obtain ⟨k,hk,z,h⟩ := CapPreTM2.encoded_pre ht v
  have hRel : Related preLayout Phase.pre (fun _ => .sqrt (.init .take))
      (CapPreTM2.input (bits ell T) v) (input (bits ell T) v) := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  obtain ⟨d,hRun,hP,hF⟩ := halt_to_next preLayout Phase.pre (fun _ => .sqrt (.init .take))
    CapPreTM2.machine machine (fun _ => rfl) h hRel
  have hS : d=s := by
    apply frame_eq preLayout
    · refine hP.trans ?_
      funext b
      cases b <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
    · intro j hj
      refine (hF j hj).trans ?_
      cases j with
      | pre b => exact False.elim (hj b rfl)
      | sqrt b => cases b <;> rfl
  rw [hS] at hRun
  obtain ⟨l,hl,g,z',h'⟩ := RawSqrtTM2.physical_raw_sqrt ha z
  let t := owned p (RawSqrtTM2.owned [] (SqrtLoopTM2.owned g (bits (sqrtWidth w) a)
      (bits (sqrtWidth w) a.sqrt) (bits (sqrtWidth w) 0) [] [] []))
  have hRel' : Related sqrtLayout Phase.sqrt (fun _ => .sqrt (.loop .bad))
      (RawSqrtTM2.input (bits w a) z) ⟨some (.sqrt (.init .take)),z,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  obtain ⟨u,hU,hP',hF'⟩ := relocate_tail sqrtLayout Phase.sqrt (fun _ => .sqrt (.loop .bad))
      RawSqrtTM2.machine machine (raw_code g z' _) h' (by simp) hRel'
  have hT : u.stk=t := by
    apply frame_eq sqrtLayout
    · refine hP'.2.2.trans ?_
      funext b
      cases b <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
    · intro j hj
      refine (hF' j hj).trans ?_
      cases j with
      | pre b => cases b <;> first | rfl | exact False.elim (hj .raw rfl)
      | sqrt b => cases b with
        | raw => rfl
        | revA => rfl
        | revHot => rfl
        | loop b => exact False.elim (hj (.loop b) rfl)
  have hU' : u=⟨some (.sqrt (.loop (.done g))),z',t⟩ := by
    rcases u with ⟨pc,r,st⟩
    obtain ⟨hp',hv,_⟩ := hP'
    change pc=some (.sqrt (.loop (.done g))) at hp'
    change r=z' at hv
    change st=t at hT
    subst pc; subst r; subst st; rfl
  rw [hU'] at hU
  exact ⟨k+l,Nat.add_le_add hk hl,g,z',ticks_join hRun hU⟩

end Patience.Orders.Query.CapPrefixTM2
