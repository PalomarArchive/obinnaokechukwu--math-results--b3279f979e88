module
public import Patience.OrdersRectangleRawSimpleTM2
public import Patience.OrdersCapTM2

/-! The large rectangle branch sends its actual computed span word to the
standard cap controller. Six original inputs and all other raw banks are
physically framed. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleRawCapTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler
abbrev Register := RectangleRawSimpleTM2.Register
inductive Bank | raw (b : RectangleRawSimpleTM2.Bank) | cap (b : CapTM2.Bank)
deriving DecidableEq, Repr
abbrev Alphabet : Bank → Type
 | .raw b => RectangleRawSimpleTM2.Alphabet b
 | .cap b => CapTM2.Alphabet b
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
instance : Finite Bank := by
  let f : Bank → RectangleRawSimpleTM2.Bank ⊕ CapTM2.Bank
    | .raw b => .inl b
    | .cap b => .inr b
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance alphFinite : ∀ b : Bank, Fintype (Alphabet b)
  | .raw _ => inferInstanceAs (Fintype Bool)
  | .cap b => inferInstanceAs (Fintype (CapTM2.Alphabet b))
inductive Phase | raw (p : RectangleRawSimpleTM2.Phase) | cap (selected : Bool) (p : CapTM2.Phase) | bad
instance : Finite Phase := by
  let f : Phase → RectangleRawSimpleTM2.Phase ⊕ ((Bool × CapTM2.Phase) ⊕ Unit)
    | .raw p => .inl p
    | .cap b p => .inr (.inl (b,p))
    | .bad => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.raw (.front (.choose,.left false))⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def rawLayout : Layout RectangleRawSimpleTM2.Alphabet Alphabet :=
  ⟨⟨Bank.raw,fun _ _ h=>Bank.raw.inj h⟩,fun _=>Equiv.refl _⟩
def spanBank : Bank := .raw (.inr (.inl .span))
def capSlot : CapTM2.Bank → Bank
  | .front (.pre .raw) => spanBank
  | b => .cap b

def capRaw : CapTM2.Bank := .front (.pre .raw)
private theorem capSlot_eq (b : CapTM2.Bank) :
    capSlot b=if b=capRaw then spanBank else .cap b := by
  cases b with
  | front b => cases b with
    | pre b => cases b <;> simp [capSlot,capRaw,spanBank]
    | sqrt b => simp [capSlot,capRaw]
  | post b => simp [capSlot,capRaw]

def capLayout : Layout CapTM2.Alphabet Alphabet :=
  ⟨⟨capSlot,by
      intro a b h
      rw [capSlot_eq,capSlot_eq] at h
      by_cases ha : a=capRaw <;> by_cases hb : b=capRaw <;>
        simp_all [spanBank]⟩,
    fun b=>by cases b with
      | front b => cases b with
        | pre b => cases b <;> exact Equiv.refl _
        | sqrt b => exact Equiv.refl _
      | post b => exact Equiv.refl _⟩

def machine : Phase → Stmt
  | .raw (.large b) => .goto (fun _ => .cap b (.front (.pre (.width (.scan,3)))))
  | .raw p => relocate rawLayout Phase.raw (fun _=>.bad) (RectangleRawSimpleTM2.machine p)
  | .cap _ (.done _) => .halt
  | .cap b p => relocate capLayout (Phase.cap b) (fun _=>.bad) (CapTM2.machine p)
  | .bad => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | raw p => cases p <;> first | (simp only [machine,relocate_calls]; exact (RectangleRawSimpleTM2.stack_calls _).trans (by decide)) | exact Nat.zero_le _
  | cap b p => cases p <;> first | (simp only [machine,relocate_calls]; exact CapTM2.stack_calls _) | exact Nat.zero_le _
  | bad => exact Nat.zero_le _

def lifted (s : RectangleRawSimpleTM2.Stacks) : Stacks
  | .raw b => s b
  | .cap _ => []
def input (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  ⟨some (.raw (.front (.choose,.left false))),v,lifted (RectangleRawSimpleTM2.rawInput w m n rank q i j v).stk⟩

private theorem raw_code (p : RectangleRawSimpleTM2.Phase) (v : Register)
    (s : RectangleRawSimpleTM2.Stacks) (u : RectangleRawSimpleTM2.Cfg)
    (h : TM2.step RectangleRawSimpleTM2.machine ⟨some p,v,s⟩=some u) (hu : u.l≠none) :
    machine (.raw p)=relocate rawLayout Phase.raw (fun _=>.bad) (RectangleRawSimpleTM2.machine p) := by
  cases p <;> try rfl
  change some (⟨none,v,s⟩ : RectangleRawSimpleTM2.Cfg)=some u at h
  cases h
  exact False.elim (hu rfl)

private theorem cap_code (b : Bool) (p : CapTM2.Phase) (v : Register)
    (s : CapTM2.Stacks) (u : CapTM2.Cfg)
    (h : TM2.step CapTM2.machine ⟨some p,v,s⟩=some u) (hu : u.l≠none) :
    machine (.cap b p)=relocate capLayout (Phase.cap b) (fun _=>.bad) (CapTM2.machine p) := by
  cases p <;> try rfl
  change some (⟨none,v,s⟩ : CapTM2.Cfg)=some u at h
  cases h
  exact False.elim (hu rfl)

private theorem lifted_project (s : RectangleRawSimpleTM2.Stacks) :
    project rawLayout (lifted s)=s := by
  funext b
  change List.map id _ = _
  rw [List.map_id_fun]
  rfl

def price (w : ℕ) := 93*w+355+1+CapTM2.price (w+5)

/-- Actual large rectangle front through the cap. The physical
cap bank holds exact width w+8 cap bits; all raw banks
other than the consumed span are unchanged. -/
theorem physical_large_cap {w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let T := min m n-rank+1
    let b := decide (n≤m)
    let raw := RectangleRawSimpleTM2.rawOwned w m n rank q i j
      (RectangleRawSimpleTM2.spanValues w (min m n) rank) []
    ∃ k≤price w, ∃ g : SqrtLoopTM2.Flags, ∃ z : Register, ∃ s : Stacks,
      Ticks (TM2.step machine) k (input w m n rank q i j v)
        ⟨some (.cap b (.done g)),z,s⟩ ∧
      s (.cap (.post .out))=bits (w+8) (Query.cap T) ∧
      (∀ u : RectangleRawSimpleTM2.Bank, Bank.raw u≠spanBank → s (.raw u)=raw u) := by
  dsimp only
  let T := min m n-rank+1
  let b := decide (n≤m)
  let raw := RectangleRawSimpleTM2.rawOwned w m n rank q i j
    (RectangleRawSimpleTM2.spanValues w (min m n) rank) []
  let t := lifted raw
  have hN : min m n<2^w := (min_le_left ..).trans_lt hm
  have hw : 2^(w+5)=2^w*32 := by rw [pow_add]; rfl
  have hT : T<2^(w+5) := by unfold T; omega
  obtain ⟨k,hK,h⟩ := RectangleRawSimpleTM2.raw_large_boundary hm hn hk hi hj hL q v
  have hRel : Related rawLayout Phase.raw (fun _=>.bad)
      (RectangleRawSimpleTM2.rawInput w m n rank q i j v) (input w m n rank q i j v) :=
    ⟨rfl,rfl,lifted_project _⟩
  obtain ⟨d,hD,hP,hF⟩ := relocate_active rawLayout Phase.raw (fun _=>.bad)
    RectangleRawSimpleTM2.machine machine raw_code h (by simp) hRel
  have hS : d.stk=t := by
    funext j
    cases j with
    | raw u =>
      exact (List.map_injective_iff.mpr (rawLayout.symbols u).symm.injective) (congrFun (hP.2.2.trans (lifted_project _).symm) u)
    | cap _ => exact hF _ (fun u e=>by cases e)
  have hD' : d=⟨some (.raw (.large b)),some true,t⟩ := by
    rcases d with ⟨pc,r,s⟩
    obtain ⟨hp,hv,_⟩ := hP
    change pc=some (.raw (.large b)) at hp
    change r=some true at hv
    change s=t at hS
    subst pc; subst r; subst s; rfl
  rw [hD'] at hD
  have hSwitch : Ticks (TM2.step machine) 1 ⟨some (.raw (.large b)),some true,t⟩
      ⟨some (.cap b (.front (.pre (.width (.scan,3))))),some true,t⟩ := ticks_one rfl
  obtain ⟨l,hl,g,z,s,h',hPost,hOut⟩ := CapTM2.physical_cap hT (some true)
  have hR' : Related capLayout (Phase.cap b) (fun _=>.bad)
      (CapTM2.input (bits (w+5) T) (some true))
      ⟨some (.cap b (.front (.pre (.width (.scan,3))))),some true,t⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j with
    | front x =>
      cases x with
      | pre x => cases x <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; first | rfl | (rename_i b; cases b <;> rfl))
      | sqrt x => cases x <;> rfl
    | post x => cases x <;> rfl
  obtain ⟨d',hD'',hP',hF'⟩ := relocate_active capLayout (Phase.cap b) (fun _=>.bad)
      CapTM2.machine machine (cap_code b) h' (by simp) hR'
  obtain ⟨pc,r,u⟩ := d'
  obtain ⟨hpc,hr,hProj⟩ := hP'
  change pc=some (.cap b (.done g)) at hpc
  change r=z at hr
  subst pc; subst r
  have e := congrFun hProj (CapTM2.Bank.post .out)
  change List.map id (u (.cap (.post .out)))=s (.post .out) at e
  rw [List.map_id_fun] at e
  refine ⟨k+1+l,?_,g,z,u,ticks_join (ticks_join hD hSwitch) hD'',e.trans hOut,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add_right hK 1) hl
  · intro j hj
    exact hF' (.raw j) (fun z he=>by
      cases z with
      | front z => cases z with
        | pre z => cases z <;> first | exact hj he | cases he
        | sqrt z => cases he
      | post z => cases he)

end Patience.Orders.Query.RectangleRawCapTM2
