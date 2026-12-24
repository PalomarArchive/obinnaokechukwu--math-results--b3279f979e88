module
public import Patience.OrdersCapMinusTM2
public import Patience.OrdersCapScaleTM2
public import Patience.OrdersCapWidthTM2

/-! # Literal finite-stack pre-square-root cap stages
Every output bank is the next child's input owner by static relocation.
Archived operands remain distinct and untouched. Unused nested tags are
empty banks, not additional owners of a live word. -/
@[expose] public section
namespace Patience.Orders.Query.CapPreTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

inductive Bank
  | raw | widthScratch | widthCount | wide | difference | scaled | arg
  | sub (b : CapMinusTM2.Bank)
  | scale (b : CapScaleTM2.Bank)
  | inc (b : CapIncrementTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .widthCount => Unit
  | _ => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .widthCount => inferInstanceAs (Fintype Unit)
  | .raw | .widthScratch | .wide | .difference | .scaled | .arg
  | .sub _ | .scale _ | .inc _ => inferInstanceAs (Fintype Bool)
abbrev Register := ConditionalTM2.Register

inductive Phase
  | width (p : CapWidthTM2.Phase)
  | sub (p : CapMinusTM2.Phase)
  | scale (p : CapScaleTM2.Phase)
  | prepareInc
  | inc (p : CapIncrementTM2.Phase)
  | done

private theorem scaleFinite : Finite CapScaleTM2.Phase := by
  let f : CapScaleTM2.Phase → SpanWordTransformTM2.Phase ⊕
      (SqrtSquareWireTM2.Phase ⊕ (MultiplicationTM2.Phase ⊕ Unit)) :=
    fun
    | .lit p => .inl p
    | .wire p => .inr (.inl p)
    | .mul p => .inr (.inr (.inl p))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Finite Phase := by
  let _ := scaleFinite
  let f : Phase → CapWidthTM2.Phase ⊕ (CapMinusTM2.Phase ⊕
      (CapScaleTM2.Phase ⊕ (Unit ⊕ (CapIncrementTM2.Phase ⊕ Unit)))) :=
    fun
    | .width p => .inl p
    | .sub p => .inr (.inl p)
    | .scale p => .inr (.inr (.inl p))
    | .prepareInc => .inr (.inr (.inr (.inl ())))
    | .inc p => .inr (.inr (.inr (.inr (.inl p))))
    | .done => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def widthSlot : CapWidthTM2.Bank → Bank
  | .source => .raw | .scratch => .widthScratch | .output => .wide | .count => .widthCount
def subSlot : CapMinusTM2.Bank → Bank
  | .source => .wide | .out => .difference | b => .sub b
def scaleSlot : CapScaleTM2.Bank → Bank
  | .source => .difference | .out => .scaled | b => .scale b
def incSlot : CapIncrementTM2.Bank → Bank
  | .source => .scaled | .out => .arg | b => .inc b

def widthLayout : Layout CapWidthTM2.Alphabet Alphabet :=
  ⟨⟨widthSlot,by intro a b h; cases a <;> cases b <;> simp_all [widthSlot]⟩, fun k => by cases k <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit⟩
def subLayout : Layout CapMinusTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h; cases a <;> cases b <;> simp_all [subSlot]⟩, fun k => by cases k <;> exact Equiv.refl Bool⟩
def scaleLayout : Layout CapScaleTM2.Alphabet Alphabet :=
  ⟨⟨scaleSlot,by intro a b h; cases a <;> cases b <;> simp_all [scaleSlot]⟩, fun k => by cases k <;> exact Equiv.refl Bool⟩
def incLayout : Layout CapIncrementTM2.Alphabet Alphabet :=
  ⟨⟨incSlot,by intro a b h; cases a <;> cases b <;> simp_all [incSlot]⟩, fun k => by cases k <;> exact Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .width p => relocate widthLayout Phase.width (fun _ => .sub (.lit (.take (.literal 3)))) (CapWidthTM2.machine p)
  | .sub p => relocate subLayout Phase.sub (fun _ => .scale (.lit (.take (.literal 4)))) (CapMinusTM2.machine p)
  | .scale p => relocate scaleLayout Phase.scale (fun _ => .prepareInc) (CapScaleTM2.machine p)
  | .prepareInc => .load (fun _ => none) (.goto (fun _ => .inc (.lit (.take (.literal 1)))))
  | .inc p => relocate incLayout Phase.inc (fun _ => .done) (CapIncrementTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | width p => rw [machine,relocate_calls]; exact CapWidthTM2.stack_calls p
  | sub p => rw [machine,relocate_calls]; exact CapMinusTM2.stack_calls p
  | scale p => rw [machine,relocate_calls]; exact CapScaleTM2.stack_calls p
  | inc p => rw [machine,relocate_calls]; exact CapIncrementTM2.stack_calls p
  | prepareInc | done => decide

structure Values where
  raw : List Bool := []
  widthCount : List Unit := []
  wide : List Bool := []
  difference : List Bool := []
  subLiteral : List Bool := []
  trial : List Bool := []
  scaled : List Bool := []
  scaleLiteral : List Bool := []
  arg : List Bool := []
  incLiteral : List Bool := []

def owned (s : Values) : Stacks
  | .raw => s.raw | .widthCount => s.widthCount | .wide => s.wide
  | .difference => s.difference | .scaled => s.scaled | .arg => s.arg
  | .sub .literal => s.subLiteral | .sub .trial => s.trial
  | .scale .literal => s.scaleLiteral | .inc .literal => s.incLiteral
  | _ => []

def input (xs : List Bool) (v : Register) : Cfg :=
  ⟨some (.width (.scan,3)),v,owned {raw := xs}⟩

def completed (w T : ℕ) : Values :=
  { widthCount := List.replicate w (), wide := bits w T, difference := bits w (T-3),
    subLiteral := bits w 3, trial := bits w (if T<3 then T else T-3), scaled := bits w (4*(T-3)),
    scaleLiteral := bits w 4, arg := bits w (4*(T-3)+1), incLiteral := bits w 1 }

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




theorem width_round (s : Values) (v : Register) (he : s.wide=[]) (hc : s.widthCount=[]) :
    ∃ n≤5*s.raw.length+10, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.width (.scan,3)),v,owned s⟩
      ⟨some (.sub (.lit (.take (.literal 3)))),r,
        owned {s with raw := [],wide := s.raw++List.replicate 3 false,widthCount := List.replicate (s.raw.length+3) ()}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapWidthTM2.encoded_width 3 s.raw v
  refine ⟨k,by simpa using hk,r,?_⟩
  apply linked_exact widthLayout Phase.width (fun _ => .sub (.lit (.take (.literal 3)))) CapWidthTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,widthLayout,widthSlot,owned,CapWidthTM2.bank,CapWidthMachine.start,he,hc])
    all_goals first | (change List.map id _ = _; rw [List.map_id_fun]; rfl) |
      (change List.map id _ ++ [false,false,false] = _; rw [List.map_id_fun]; rfl)
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .source rfl) | (exfalso; exact hj .output rfl) | (exfalso; exact hj .count rfl) | (rename_i b; cases b <;> rfl)

theorem sub_round (s : Values) (v : Register) (w T : ℕ) (ht : T<2^w) (h3 : 3<2^w)
    (hw : s.wide=bits w T) (hd : s.difference=[]) (hl : s.subLiteral=[]) (htr : s.trial=[]) :
    ∃ n≤35*w+20, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.sub (.lit (.take (.literal 3)))),v,owned s⟩
      ⟨some (.scale (.lit (.take (.literal 4)))),r,
        owned {s with difference := bits w (T-3),subLiteral := bits w 3,trial := bits w (if T<3 then T else T-3)}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapMinusTM2.encoded_minus 3 ht h3 v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact subLayout Phase.sub (fun _ => .scale (.lit (.take (.literal 4)))) CapMinusTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,subLayout,subSlot,owned,CapMinusTM2.owned,hw,hd,hl,htr] <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl) |
      (rename_i b; cases b <;> first | rfl | (exfalso; exact hj .literal rfl) | (exfalso; exact hj .trial rfl))

theorem scale_round (s : Values) (v : Register) (w x : ℕ) (h4 : 4<2^w) (hx : x<2^w) (hf : 4*x<2^w)
    (hsrc : s.difference=bits w x) (hO : s.scaled=[]) (hl : s.scaleLiteral=[]) :
    ∃ n≤CapScaleTM2.price w, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.scale (.lit (.take (.literal 4)))),v,owned s⟩
      ⟨some .prepareInc,r,
        owned {s with scaled := bits w (4*x),scaleLiteral := bits w 4}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapScaleTM2.encoded_scale h4 hx hf v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact scaleLayout Phase.scale (fun _ => .prepareInc) CapScaleTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,scaleLayout,scaleSlot,owned,CapScaleTM2.owned,hsrc,hO,hl] <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl) |
      (rename_i b; cases b <;> first | rfl | (exfalso; exact hj .literal rfl))

theorem inc_round (s : Values) (v : Register) (w x : ℕ) (hf : x+1<2^w)
    (hsrc : s.scaled=bits w x) (hO : s.arg=[]) (hl : s.incLiteral=[]) :
    ∃ n≤26*w+15, ∃ r, Ticks (TM2.step machine) n
      ⟨some .prepareInc,v,owned s⟩
      ⟨some .done,r,owned {s with arg := bits w (x+1),incLiteral := bits w 1}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapIncrementTM2.encoded_increment hf
  have hgo : Ticks (TM2.step machine) 1 ⟨some .prepareInc,v,owned s⟩
        ⟨some (.inc (.lit (.take (.literal 1)))),none,owned s⟩ := ticks_one rfl
  refine ⟨1+k,by omega,r,ticks_join hgo ?_⟩
  apply linked_exact incLayout Phase.inc (fun _ => .done) CapIncrementTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,incLayout,incSlot,owned,CapIncrementTM2.owned,hsrc,hO,hl] <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl) |
      (rename_i b; cases b <;> first | rfl | (exfalso; exact hj .literal rfl))

def price (ell : ℕ) :=
  let w := ell+3
  5*ell+20*w^2+90*w+58

theorem encoded_pre {ell T : ℕ} (ht : T<2^ell) (v : Register) :
    ∃ n≤price ell, ∃ r, Ticks (TM2.step machine) n (input (bits ell T) v)
      ⟨none,r,owned (completed (ell+3) T)⟩ := by
  let w := ell+3
  let d := T-3
  let z := 4*d
  let a := z+1
  have hw : 2^w=2^ell*8 := by unfold w; rw [pow_add]; rfl
  have hp : 0<2^ell := by positivity
  have hT : T<2^w := by omega
  have hd : d<2^w := by change T-3<2^w; omega
  have ha : a<2^w := by change 4*(T-3)+1<2^w; omega
  have hz : z<2^w := by change 4*(T-3)<2^w; change 4*(T-3)+1<2^w at ha; omega
  let s₀ : Values := {raw := bits ell T}
  let s₁ : Values := {widthCount := List.replicate w (),wide := bits w T}
  let s₂ : Values := {s₁ with difference := bits w d,subLiteral := bits w 3,trial := bits w (if T<3 then T else d)}
  let s₃ : Values := {s₂ with scaled := bits w z,scaleLiteral := bits w 4}
  let s₄ : Values := completed w T
  obtain ⟨j,hj,r₁,h₁⟩ := width_round s₀ v rfl rfl
  have hpad : bits ell T++List.replicate 3 false=bits w T :=
    SpanPacketMachine.high_zeros ht 3
  have h₁' : Ticks (TM2.step machine) j (input (bits ell T) v)
      ⟨some (.sub (.lit (.take (.literal 3)))),r₁,owned s₁⟩ := by
    simpa only [s₀,s₁,input,bits_length,hpad,w] using h₁
  obtain ⟨k,hk,r₂,h₂⟩ := sub_round s₁ r₁ w T hT (by omega) rfl rfl rfl rfl
  have h₂' : Ticks (TM2.step machine) k ⟨some (.sub (.lit (.take (.literal 3)))),r₁,owned s₁⟩
      ⟨some (.scale (.lit (.take (.literal 4)))),r₂,owned s₂⟩ := h₂
  obtain ⟨l,hl,r₃,h₃⟩ := scale_round s₂ r₂ w d (by omega) hd hz rfl rfl rfl
  have h₃' : Ticks (TM2.step machine) l ⟨some (.scale (.lit (.take (.literal 4)))),r₂,owned s₂⟩
      ⟨some .prepareInc,r₃,owned s₃⟩ := h₃
  obtain ⟨m,hm,r₄,h₄⟩ := inc_round s₃ r₃ w z ha rfl rfl rfl
  have h₄' : Ticks (TM2.step machine) m ⟨some .prepareInc,r₃,owned s₃⟩
      ⟨some .done,r₄,owned s₄⟩ := h₄
  have h₅ : Ticks (TM2.step machine) 1 ⟨some .done,r₄,owned s₄⟩ ⟨none,r₄,owned s₄⟩ := ticks_one rfl
  simp only [s₀,bits_length] at hj
  unfold CapScaleTM2.price at hl
  refine ⟨j+k+l+m+1,?_,r₄,ticks_join (ticks_join (ticks_join (ticks_join h₁' h₂') h₃') h₄') h₅⟩
  unfold price
  change j+k+l+m+1≤5*ell+20*w^2+90*w+58
  omega

end Patience.Orders.Query.CapPreTM2
