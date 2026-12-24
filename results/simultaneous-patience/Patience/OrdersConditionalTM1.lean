module
public import Patience.OrdersCountedStackCompiler

/-! # Single-tape conditional subtraction with an explicit quadratic bound -/
@[expose] public section
namespace Patience.Orders.Binary.ConditionalTM1
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance phaseInitial : Inhabited Phase := ⟨.left false⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit Bank.input bs)

theorem input_eq (bs : List Bool) : TM2.init Bank.input bs = input bs := by
  change (⟨_,none,Function.update default Bank.input bs⟩ : Cfg)=input bs
  unfold input
  congr 1
  funext k
  cases k <;> rfl

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) := by
  rw [←input_eq]
  exact trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) Bank.input bs

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k <;> first | exact le_rfl | exact Nat.zero_le _

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

noncomputable def controlSet : Finset Phase := Finset.univ

theorem stack_support : TM2.Supports machine controlSet := by
  classical
  have mem (q : Phase) : q∈controlSet := by
    unfold controlSet
    exact Finset.mem_univ _
  refine ⟨mem _,fun q _ => ?_⟩
  cases q <;> first | trivial | exact fun _ => mem _

theorem finite_control : ∃ S, TM1.Supports (tr machine) S :=
  ⟨_,tr_supports machine stack_support⟩

theorem encoded_conditional (w x d : ℕ) (hx : x<2^w) (hd : d<2^w) :
    let i := ConditionalMachine.interleave (bits w x) (bits w d)
    let o := decide (d≤x)::bits w (if x<d then x else x-d)
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤(7*w+4)*(18*w+12), ∃ v,
      TrCfg ⟨none,v,bank ⟨.done,[],[],[],o⟩⟩ z ∧
      Ticks (TM1.step (tr machine)) t (tapeInput i) z := by
  intro i o
  obtain ⟨k,hk,v,h⟩ := ConditionalTM2.encoded_conditional w x d hx hd
  have he : i.length=2*w := (ConditionalMachine.io_correct w x d hx hd).1
  have hb : Bounded (input i).stk (2*w) := by rw [←he]; exact input_bound i
  obtain ⟨z,t,ht,hr,hs⟩ := translate_run machine h (input_related i) (2*w) 1 hb stack_calls
  refine ⟨z,t,ht.trans ?_,v,hr,hs⟩
  exact Nat.mul_le_mul hk (by omega)

end Patience.Orders.Binary.ConditionalTM1
