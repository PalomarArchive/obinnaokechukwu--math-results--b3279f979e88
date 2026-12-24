module
public import Patience.OrdersRecipeRawGeometryFinite

/-! # Prepared-stream frame for the actual raw geometry handoff.
Arbitrary caller-owned banks are framed by a disjoint static embedding.
In particular the prepared factor stream and template are unchanged. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRawGeometryFrameTM2
open Turing Turing.TM2to1 Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls Bounded)
open CountedTapeShuttle (TapeCfg)
abbrev Raw := RecipeRawNumberedGeometryTM2.Bank
abbrev Phase := RecipeRawNumberedGeometryTM2.Phase
abbrev Register := RecipeRawNumberedGeometryTM2.Register

variable {F : Type} (Γ : F → Type)

def Alphabet : Raw ⊕ F → Type
  | .inl _ => Bool
  | .inr k => Γ k

def layout : Layout RecipeRawNumberedGeometryTM2.Alphabet (Alphabet Γ) :=
  ⟨⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩,fun _ => Equiv.refl Bool⟩
def machine (p : Phase) : TM2.Stmt (Alphabet Γ) Phase Register :=
  relocate (layout Γ) id (fun _ => .invalid) (RecipeRawNumberedGeometryTM2.machine p)
def frameBanks (s : RecipeRawNumberedGeometryTM2.Stacks) (f : ∀ k, List (Γ k)) :
    ∀ j, List (Alphabet Γ j)
  | .inl k => s k
  | .inr k => f k

theorem stack_calls (p : Phase) : stackCalls (machine Γ p)≤1 := by
  rw [machine,relocate_calls]
  exact RecipeRawNumberedGeometryTM2.stack_calls p

variable [DecidableEq F]

theorem framed_execution {n : ℕ} {a b : RecipeRawNumberedGeometryTM2.Cfg}
    (h : Ticks (TM2.step RecipeRawNumberedGeometryTM2.machine) n a b) (hb : b.l≠none)
    (f : ∀ k,List (Γ k)) :
    Ticks (TM2.step (machine Γ)) n
      ⟨a.l,a.var,frameBanks Γ a.stk f⟩ ⟨b.l,b.var,frameBanks Γ b.stk f⟩ := by
  have ha : a.l≠none := by
    cases h with
    | nil => exact hb
    | cons h _ => intro e; rcases a with ⟨l,v,s⟩; change l=none at e; subst l; cases h
  have e : Related (layout Γ) id (fun _ => RecipeRawNumberedGeometryTM2.Phase.invalid) a
      ⟨a.l,a.var,frameBanks Γ a.stk f⟩ := by
    refine ⟨?_,rfl,?_⟩
    · cases l : a.l with | none => exact False.elim (ha l) | some p => simp [Label,l]
    · funext k; change List.map id (a.stk k)=a.stk k; rw [List.map_id_fun]; rfl
  obtain ⟨d,hd,hr,hf⟩ := relocate_run (layout Γ) id (fun _ => RecipeRawNumberedGeometryTM2.Phase.invalid)
    RecipeRawNumberedGeometryTM2.machine (machine Γ) (fun _ => rfl) h e
  obtain ⟨dl,dv,ds⟩ := d
  obtain ⟨hl,hv,hs⟩ := hr
  have hl' : dl=b.l := by cases l : b.l with | none => exact False.elim (hb l) | some p => simpa [Label,l] using hl
  change dv=b.var at hv
  subst dl
  subst dv
  have es : ds=frameBanks Γ b.stk f := by
    funext j
    cases j with
    | inl k =>
      have h := congrFun hs k
      change List.map id (ds (.inl k))=b.stk k at h
      rwa [List.map_id_fun] at h
    | inr k => exact hf _ (by intro j e; cases e)
  rw [es] at hd
  exact hd

theorem framed_tape {n : ℕ} {a b : RecipeRawNumberedGeometryTM2.Cfg}
    (h : Ticks (TM2.step RecipeRawNumberedGeometryTM2.machine) n a b) (hb : b.l≠none)
    (f : ∀ k,List (Γ k)) (B : ℕ) (hB : Bounded (frameBanks Γ a.stk f) B)
    (x : TapeCfg (Alphabet Γ) Phase Register) (hx : TrCfg ⟨a.l,a.var,frameBanks Γ a.stk f⟩ x) :
    ∃ y : TapeCfg (Alphabet Γ) Phase Register, ∃ k≤n*(2*(B+n)+4),
      TrCfg ⟨b.l,b.var,frameBanks Γ b.stk f⟩ y ∧
      Ticks (TM1.step (tr (machine Γ))) k x y := by
  obtain ⟨y,k,hk,he,hr⟩ := CountedStackCompiler.translate_run (machine Γ)
    (framed_execution Γ h hb f) hx B 1 hB (stack_calls Γ)
  exact ⟨y,k,by simpa [Nat.mul_one, Nat.one_mul, Nat.add_comm 1] using hk,he,hr⟩

end Patience.Orders.Query.RecipeRawGeometryFrameTM2
