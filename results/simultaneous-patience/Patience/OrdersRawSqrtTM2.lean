module
public import Patience.OrdersSqrtInitTM2
public import Patience.OrdersSqrtLoopTM2
public import Patience.OrdersRawSqrtMachine

/-! Exact standard raw square-root machine, with the initializer's physical
arg/root/hot/todo owners shared with the variable-length loop. -/
@[expose] public section
namespace Patience.Orders.Query.RawSqrtTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler

abbrev I := SqrtInitTM2.Phase
abbrev L := SqrtLoopTM2.Phase
abbrev Register := SqrtLoopTM2.Register
inductive Bank | raw | revA | revHot | loop (b : SqrtLoopTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .loop b => SqrtLoopTM2.Alphabet b
  | _ => Bool
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
instance alphFinite : ∀ b : Bank, Fintype (Alphabet b)
  | .loop b => inferInstanceAs (Fintype (SqrtLoopTM2.Alphabet b))
  | .raw | .revA | .revHot => inferInstanceAs (Fintype Bool)
inductive Phase | init (p : I) | loop (p : L)
instance : Finite Phase := by
  let f : Phase → I ⊕ L
    | .init p => .inl p
    | .loop p => .inr p
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.init .take⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def initSlot : SqrtInitTM2.Bank → Bank
  | .raw => .raw | .revA => .revA | .revHot => .revHot
  | .arg => .loop .radicand | .root => .loop .root0
  | .hot => .loop .hot0 | .todo => .loop .todo

def initLayout : Layout SqrtInitTM2.Alphabet Alphabet :=
  ⟨⟨initSlot,by intro x y h; cases x <;> cases y <;> simp_all [initSlot]⟩,
    fun k => by cases k <;> exact Equiv.refl _⟩

def loopLayout : Layout SqrtLoopTM2.Alphabet Alphabet :=
  ⟨⟨Bank.loop,fun _ _ h => Bank.loop.inj h⟩,fun _ => Equiv.refl _⟩

def machine : Phase → Stmt
  | .init p => relocate initLayout Phase.init (fun _ => .loop (.ready (false,false))) (SqrtInitTM2.machine p)
  | .loop p => relocate loopLayout Phase.loop (fun _ => .loop .bad) (SqrtLoopTM2.machine p)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | init p => rw [machine,relocate_calls]; exact SqrtInitTM2.stack_calls p
  | loop p => rw [machine,relocate_calls]; exact (SqrtLoopTM2.stack_calls p).trans (by decide)

def owned (raw : List Bool) (s : SqrtLoopTM2.Stacks) : Stacks
  | .raw => raw
  | .revA | .revHot => []
  | .loop b => s b

def input (xs : List Bool) (v : Register) : Cfg :=
  ⟨some (.init .take),v,owned xs (fun _ => [])⟩

private theorem frame_eq {B : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (s t : Stacks) (hP : project e s=project e t)
    (hF : ∀ j, (∀ k, j≠e.slot k) → s j=t j) : s=t := by
  funext j
  by_cases hm : ∃ k, j=e.slot k
  · obtain ⟨k,rfl⟩ := hm
    exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hP k)
  · exact hF _ (fun k hk => hm ⟨k,hk⟩)

private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

theorem physical_init {ell a : ℕ} (ha : a<2^ell) (v : Register) :
    let w := sqrtWidth ell
    ∃ k≤12*ell+7, ∃ z : Register,
      Ticks (TM2.step machine) k (input (bits ell a) v)
        ⟨some (.loop (.ready (false,false))),z,
          owned [] (SqrtLoopTM2.owned (false,false) (bits w a) (bits w 0)
            (bits w (SqrtLoopMachine.hot ell)) [] [] (List.replicate ell ()))⟩ := by
  dsimp only
  let w := sqrtWidth ell
  let t := owned [] (SqrtLoopTM2.owned (false,false) (bits w a) (bits w 0)
    (bits w (SqrtLoopMachine.hot ell)) [] [] (List.replicate ell ()))
  obtain ⟨k,hk,z,h⟩ := SqrtInitTM2.encoded_init (bits ell a) v
  have hw : ell+(ell+1)=sqrtWidth ell := by unfold sqrtWidth; omega
  simp only [bits_length,RawSqrtMachine.marker_bits] at hk h
  rw [SpanPacketMachine.high_zeros ha (ell+1),SpanPacketMachine.high_zeros (RawSqrtMachine.hot_fits ell) (ell+1),←bits_zero,hw] at h
  have hR : Related initLayout Phase.init (fun _ => .loop (.ready (false,false)))
      (SqrtInitTM2.active (SqrtInitMachine.start (bits ell a)) v) (input (bits ell a) v) := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  obtain ⟨d,hRun,hProj,hFrame⟩ := halt_to_next initLayout Phase.init (fun _ => .loop (.ready (false,false)))
      SqrtInitTM2.machine machine (fun _ => rfl) h hR
  have p : project initLayout t = SqrtInitTM2.bank
      ⟨.done,[],[],[],bits w a,bits w (SqrtLoopMachine.hot ell),bits w 0,List.replicate ell ()⟩ := by
    funext b
    cases b <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; rfl)
  have hS : d=t := by
    apply frame_eq initLayout _ _ (hProj.trans p.symm)
    intro j hj
    refine (hFrame j hj).trans ?_
    cases j with
    | raw => exact False.elim (hj .raw rfl)
    | revA => rfl
    | revHot => rfl
    | loop b => cases b <;> first | rfl | exact False.elim (hj .arg rfl) | exact False.elim (hj .root rfl) | exact False.elim (hj .hot rfl) | exact False.elim (hj .todo rfl)
  exact ⟨k,hk,z,by rw [hS] at hRun; exact hRun⟩

theorem physical_raw_sqrt {ell a : ℕ} (ha : a<2^ell) (v : Register) :
    let w := sqrtWidth ell
    ∃ k≤RawSqrtMachine.price ell, ∃ g : SqrtLoopTM2.Flags, ∃ z : Register,
      Ticks (TM2.step machine) k (input (bits ell a) v)
        ⟨some (.loop (.done g)),z,owned [] (SqrtLoopTM2.owned g (bits w a)
          (bits w a.sqrt) (bits w 0) [] [] [])⟩ := by
  dsimp only
  let w := sqrtWidth ell
  let s := owned [] (SqrtLoopTM2.owned (false,false) (bits w a) (bits w 0)
      (bits w (SqrtLoopMachine.hot ell)) [] [] (List.replicate ell ()))
  obtain ⟨k,hk,z,h⟩ := physical_init ha v
  obtain ⟨l,hl,g,z',h'⟩ := SqrtLoopTM2.physical_sqrtRun ha (false,false) z
  let t := owned [] (SqrtLoopTM2.owned g (bits w a) (bits w a.sqrt) (bits w 0) [] [] [])
  have hs : Related loopLayout Phase.loop (fun _ => .loop .bad)
      ⟨some (.ready (false,false)),z,SqrtLoopTM2.owned (false,false) (bits w a) (bits w 0)
        (bits w (SqrtLoopMachine.hot ell)) [] [] (List.replicate ell ())⟩
      ⟨some (.loop (.ready (false,false))),z,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    change List.map id _ = _
    rw [List.map_id_fun]
    rfl
  obtain ⟨d,hRun,hP,hF⟩ := relocate_active loopLayout Phase.loop (fun _ => .loop .bad)
      SqrtLoopTM2.machine machine (fun _ _ _ _ _ _ => rfl) h' (by simp) hs
  have hS : d.stk=t := by
    apply frame_eq loopLayout _ _
    · refine hP.2.2.trans ?_
      funext b
      change _ = List.map id _
      rw [List.map_id_fun]
      rfl
    · intro j hj
      refine (hF j hj).trans ?_
      cases j with
      | raw | revA | revHot => rfl
      | loop b => exact False.elim (hj b rfl)
  have hD : d=⟨some (.loop (.done g)),z',t⟩ := by
    rcases d with ⟨pc,u,st⟩
    obtain ⟨hp,hv,_⟩ := hP
    change pc=some (.loop (.done g)) at hp
    change u=z' at hv
    change st=t at hS
    subst pc; subst u; subst st; rfl
  refine ⟨k+l,?_,g,z',?_⟩
  · unfold RawSqrtMachine.price
    omega
  · rw [hD] at hRun
    exact ticks_join h hRun

end Patience.Orders.Query.RawSqrtTM2
