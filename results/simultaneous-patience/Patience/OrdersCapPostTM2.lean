module
public import Patience.OrdersCapNarrowTM2
public import Patience.OrdersCapMinusTM2
public import Patience.OrdersCapHalfTM2

/-! # Literal finite-stack post-square-root cap stages
Consume the actual widened root and previously generated unary width.
The narrowed word and saturated predecessor stay in their own physical
banks at successive static handoffs. Every nonempty archive is retained. -/
@[expose] public section
namespace Patience.Orders.Query.CapPostTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

inductive Bank
  | root | widthCount | narrowScratch | narrowed | difference | halfCount | out
  | sub (b : CapMinusTM2.Bank)
  | half (b : CapHalfTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .widthCount | .halfCount => Unit
  | _ => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .widthCount | .halfCount => inferInstanceAs (Fintype Unit)
  | .root | .narrowScratch | .narrowed | .difference | .out | .sub _ | .half _ =>
    inferInstanceAs (Fintype Bool)
abbrev Register := ConditionalTM2.Register

inductive Phase
  | narrow (p : CapNarrowTM2.Phase)
  | sub (p : CapMinusTM2.Phase)
  | half (p : CapHalfTM2.Phase)
  | done

instance : Finite Phase := by
  let f : Phase → CapNarrowTM2.Phase ⊕ (CapMinusTM2.Phase ⊕ (CapHalfTM2.Phase ⊕ Unit)) :=
    fun
    | .narrow p => .inl p
    | .sub p => .inr (.inl p)
    | .half p => .inr (.inr (.inl p))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def narrowSlot : CapNarrowTM2.Bank → Bank
  | .source => .root | .scratch => .narrowScratch | .output => .narrowed | .count => .widthCount
def subSlot : CapMinusTM2.Bank → Bank
  | .source => .narrowed | .out => .difference | b => .sub b
def halfSlot : CapHalfTM2.Bank → Bank
  | .source => .difference | .count => .halfCount | .quotient => .out | b => .half b

def narrowLayout : Layout CapNarrowTM2.Alphabet Alphabet :=
  ⟨⟨narrowSlot,by intro a b h; cases a <;> cases b <;> simp_all [narrowSlot]⟩, fun k => by cases k <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit⟩
def subLayout : Layout CapMinusTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h; cases a <;> cases b <;> simp_all [subSlot]⟩, fun k => by cases k <;> exact Equiv.refl Bool⟩
def halfLayout : Layout CapHalfTM2.Alphabet Alphabet :=
  ⟨⟨halfSlot,by intro a b h; cases a <;> cases b <;> simp_all [halfSlot]⟩, fun k => by cases k <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit⟩

def machine : Phase → Stmt
  | .narrow p => relocate narrowLayout Phase.narrow (fun _ => .sub (.lit (.take (.literal 1)))) (CapNarrowTM2.machine p)
  | .sub p => relocate subLayout Phase.sub (fun _ => .half (.lit (.take (.literal 2)))) (CapMinusTM2.machine p)
  | .half p => relocate halfLayout Phase.half (fun _ => .done) (CapHalfTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | narrow p => rw [machine,relocate_calls]; exact CapNarrowTM2.stack_calls p
  | sub p => rw [machine,relocate_calls]; exact CapMinusTM2.stack_calls p
  | half p => rw [machine,relocate_calls]; exact CapHalfTM2.stack_calls p
  | done => decide

structure Values where
  root : List Bool := []
  widthCount : List Unit := []
  narrowed : List Bool := []
  difference : List Bool := []
  subLiteral : List Bool := []
  trial : List Bool := []
  denom : List Bool := []
  extra : List Bool := []
  halfCount : List Unit := []
  out : List Bool := []

def owned (s : Values) : Stacks
  | .root => s.root | .widthCount => s.widthCount | .narrowed => s.narrowed
  | .difference => s.difference | .out => s.out
  | .sub .literal => s.subLiteral | .sub .trial => s.trial
  | .half .denom => s.denom | .half .extra => s.extra | .halfCount => s.halfCount
  | _ => []

def input (root : List Bool) (count : List Unit) (v : Register) : Cfg :=
  ⟨some (.narrow .read),v,owned {root := root,widthCount := count}⟩

def completed (w root : ℕ) : Values :=
  { narrowed := bits w root,difference := bits w (root-1),subLiteral := bits w 1,
    trial := bits w (if root<1 then root else root-1),denom := bits (w+1) 2,
    extra := bits (w+1) ((root-1)%2),halfCount := List.replicate (w+1) (),out := bits w ((root-1)/2) }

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





theorem narrow_round (s : Values) (v : Register) (w root : ℕ) (hr : root<2^w)
    (hroot : s.root=bits (sqrtWidth w) root) (hc : s.widthCount=List.replicate w ())
    (he : s.narrowed=[]) :
    ∃ n≤6*w+5, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.narrow .read),v,owned s⟩
      ⟨some (.sub (.lit (.take (.literal 1)))),r,
        owned {s with root := [],widthCount := [],narrowed := bits w root}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapNarrowTM2.encoded_narrows hr v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact narrowLayout Phase.narrow (fun _ => .sub (.lit (.take (.literal 1)))) CapNarrowTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,narrowLayout,narrowSlot,owned,CapNarrowTM2.bank,CapNarrowMachine.start,hroot,hc,he])
    all_goals change List.map id _ = _; rw [List.map_id_fun]; rfl
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .source rfl) | (exfalso; exact hj .output rfl) |
      (exfalso; exact hj .count rfl) | (rename_i b; cases b <;> rfl)

theorem sub_round (s : Values) (v : Register) (w root : ℕ) (hr : root<2^w) (h1 : 1<2^w)
    (hw : s.narrowed=bits w root) (hd : s.difference=[]) (hl : s.subLiteral=[]) (htr : s.trial=[]) :
    ∃ n≤35*w+20, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.sub (.lit (.take (.literal 1)))),v,owned s⟩
      ⟨some (.half (.lit (.take (.literal 2)))),r,
        owned {s with difference := bits w (root-1),subLiteral := bits w 1,trial := bits w (if root<1 then root else root-1)}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapMinusTM2.encoded_minus 1 hr h1 v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact subLayout Phase.sub (fun _ => .half (.lit (.take (.literal 2)))) CapMinusTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,subLayout,subSlot,owned,CapMinusTM2.owned,hw,hd,hl,htr] <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl) |
      (rename_i b; cases b <;> first | rfl | (exfalso; exact hj .literal rfl) | (exfalso; exact hj .trial rfl))

theorem half_round (s : Values) (v : Register) (w x : ℕ) (h2 : 2<2^w) (hx : x<2^w)
    (hs : s.difference=bits w x) (hd : s.denom=[]) (he : s.extra=[])
    (hc : s.halfCount=[]) (ho : s.out=[]) :
    ∃ n≤22*w^2+59*w+23, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.half (.lit (.take (.literal 2)))),v,owned s⟩
      ⟨some .done,r,
        owned {s with denom := bits (w+1) 2,extra := bits (w+1) (x%2),halfCount := List.replicate (w+1) (),out := bits w (x/2)}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapHalfTM2.encoded_half h2 hx v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact halfLayout Phase.half (fun _ => .done) CapHalfTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,halfLayout,halfSlot,owned,CapHalfTM2.owned,hs,hd,he,hc,ho] <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .quotient rfl) | (exfalso; exact hj .count rfl) |
      (rename_i b; cases b <;> first | rfl | (exfalso; exact hj .denom rfl) | (exfalso; exact hj .extra rfl))

def price (w : ℕ) := 22*w^2+100*w+49

theorem encoded_post {w root : ℕ} (h2 : 2<2^w) (hr : root<2^w) (v : Register) :
    ∃ n≤price w, ∃ r, Ticks (TM2.step machine) n
      (input (bits (sqrtWidth w) root) (List.replicate w ()) v)
      ⟨none,r,owned (completed w root)⟩ := by
  let s₀ : Values := {root := bits (sqrtWidth w) root,widthCount := List.replicate w ()}
  let s₁ : Values := {narrowed := bits w root}
  let s₂ : Values := {s₁ with difference := bits w (root-1),subLiteral := bits w 1,trial := bits w (if root<1 then root else root-1)}
  let s₃ : Values := completed w root
  obtain ⟨j,hj,r₁,h₁⟩ := narrow_round s₀ v w root hr rfl rfl rfl
  have h₁' : Ticks (TM2.step machine) j (input (bits (sqrtWidth w) root) (List.replicate w ()) v)
      ⟨some (.sub (.lit (.take (.literal 1)))),r₁,owned s₁⟩ := h₁
  obtain ⟨k,hk,r₂,h₂⟩ := sub_round s₁ r₁ w root hr (by omega) rfl rfl rfl rfl
  have h₂' : Ticks (TM2.step machine) k ⟨some (.sub (.lit (.take (.literal 1)))),r₁,owned s₁⟩
      ⟨some (.half (.lit (.take (.literal 2)))),r₂,owned s₂⟩ := h₂
  obtain ⟨l,hl,r₃,h₃⟩ := half_round s₂ r₂ w (root-1) h2 (by omega) rfl rfl rfl rfl rfl
  have h₃' : Ticks (TM2.step machine) l ⟨some (.half (.lit (.take (.literal 2)))),r₂,owned s₂⟩
      ⟨some .done,r₃,owned s₃⟩ := h₃
  have h₄ : Ticks (TM2.step machine) 1 ⟨some .done,r₃,owned s₃⟩ ⟨none,r₃,owned s₃⟩ := ticks_one rfl
  exact ⟨j+k+l+1,by unfold price; omega,r₃,ticks_join (ticks_join (ticks_join h₁' h₂') h₃') h₄⟩

end Patience.Orders.Query.CapPostTM2
