module
public import Patience.OrdersStartStockDyadicTM2

/-! # Both unary exponent owner banks at the genuine dyadic endpoint
The original decoder produces a complete frame. Its unused count bank
is outside the selected tail layout and remains physically empty. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockDyadicTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

private theorem decodeView (s : Stacks) (k : Decode) : project decodeLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem tail_prepared (s : Stacks) (a : Bool) (u : List Unit) (t : List Bool)
    (hU : countOut s a=u) (hT : s (.inr (.inr (.inl .src)))=t)
    (hf : ∀ k, k≠.inr (.inl .src) → s (.inr k)=[]) :
    project (tailLayout a) s=StartStockDyadicTailTM2.owned u [] t := by
  funext k
  cases k with
  | inl k =>
    cases k with
    | ell => cases a <;> (change List.map id _=_;rw [List.map_id_fun];exact hU)
    | _ => change List.map id _=_;rw [List.map_id_fun];exact hf _ (by decide)
  | inr k =>
    cases k with
    | inl k =>
      cases k with
      | src => change List.map id _=_;rw [List.map_id_fun];exact hT
      | _ => change List.map id _=_;rw [List.map_id_fun];exact hf _ (by decide)
    | inr k =>
      cases k with
      | inl k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];exact hf _ (by decide +revert))
      | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];exact hf _ (by decide))

theorem encoded_dyadic_owned {w n : ℕ} (t : List Bool) (ht : t.length=w)
    (h2 : 2<2^w) (hf : 2^n<2^w) (v : Register) :
    ∃ k≤price w n, ∃ s' : Stacks, ∃ a b,
      Ticks (TM2.step machine) k (initial (bits w n) t v) ⟨none,some b,s'⟩ ∧
      countOut s' a=List.replicate n () ∧ countOut s' (!a)=[] ∧ powerOut s' b=bits w (2^n) ∧
      s' (.inl .original)=bits w n ∧ s' (.inr (.inr (.inl .src)))=t := by
  let u := List.replicate n ()
  let x := bits w n
  have hn : n<2^w := (Nat.lt_pow_self (by decide : 1<2) : n<2^n).trans hf
  obtain ⟨i,hi,a,hI⟩ := RecipeBinaryToUnaryTM2.encoded_binary_to_unary hn v
  have h0 : Related decodeLayout Phase.decode (fun r => .dyadic (r.getD false) .seed)
      (RecipeBinaryToUnaryTM2.initial x v) (initial x t v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [decodeView];rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next decodeLayout Phase.decode (fun r => .dyadic (r.getD false) .seed)
    RecipeBinaryToUnaryTM2.machine machine (fun _ => rfl) hI h0
  have hU : countOut s a=u := by
    cases a with
    | false => have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.a0; rwa [decodeView] at e
    | true => have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.a1; rwa [decodeView] at e
  have hT : s (.inr (.inr (.inl .src)))=t := hF _ (by intro k eq;cases eq)
  have hFresh (k : Tail) (hne : k≠.inr (.inl .src)) : s (.inr k)=[] := by
    have e := hF (.inr k) (by intro k eq;cases eq)
    cases k with
    | inl k => exact e
    | inr k =>
      cases k with
      | inl k => cases k <;> first | exact False.elim (hne rfl) | exact e
      | inr k => exact e
  have h1 : Related (tailLayout a) (Phase.dyadic a) (fun _ => .done a)
      (StartStockDyadicTailTM2.initial u t (some a)) (⟨some (.dyadic a .seed),some a,s⟩ : Cfg) :=
    ⟨rfl,rfl,tail_prepared s a u t hU hT hFresh⟩
  obtain ⟨j,hj,p,b,hJ,hOut,hCount,hKeep⟩ := StartStockDyadicTailTM2.encoded_dyadic_tail t ht h2 hf (some a)
  obtain ⟨f,hT',hQ,hG⟩ := halt_to_next (tailLayout a) (Phase.dyadic a) (fun _ => .done a)
    StartStockDyadicTailTM2.machine machine (fun _ => rfl) hJ h1
  have hOut' : powerOut f b=bits w (2^n) := by
    cases b with
    | false =>
      have e := congrFun hQ (.inr (.inr (.inl .a0)))
      change List.map id (f (.inr (.inr (.inr (.inl .a0)))))=StartStockDyadicTailTM2.result p false at e
      rw [List.map_id_fun] at e;exact e.trans hOut
    | true =>
      have e := congrFun hQ (.inr (.inr (.inl .a1)))
      change List.map id (f (.inr (.inr (.inr (.inl .a1)))))=StartStockDyadicTailTM2.result p true at e
      rw [List.map_id_fun] at e;exact e.trans hOut
  have hCount' : countOut f a=u := by
    have e := congrFun hQ (.inl .ell)
    cases a <;> (change List.map id _=p (.inl .ell) at e; rw [List.map_id_fun] at e;exact e.trans hCount)
  have hBinary : f (.inl .original)=x := by
    have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.original
    rw [decodeView] at e
    exact (hG _ (by rintro (k|k) <;> cases a <;> cases k <;> intro eq <;> cases eq)).trans e
  have hKeep' : f (.inr (.inr (.inl .src)))=t := by
    have e := congrFun hQ (.inr (.inl .src))
    change List.map id _=p (.inr (.inl .src)) at e
    rw [List.map_id_fun] at e;exact e.trans hKeep
  have hOther : countOut f (!a)=[] := by
    cases a with
    | false =>
      have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.a1
      rw [decodeView] at e
      have hf : f (.inl .a1)=s (.inl .a1) := hG _ (by rintro (k|k) <;> cases k <;> intro eq <;> cases eq)
      exact hf.trans e
    | true =>
      have e := congrFun hP RecipeBinaryToUnaryTM2.Bank.a0
      rw [decodeView] at e
      have hf : f (.inl .a0)=s (.inl .a0) := hG _ (by rintro (k|k) <;> cases k <;> intro eq <;> cases eq)
      exact hf.trans e
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done a),some b,f⟩ ⟨none,some b,f⟩ := ticks_one rfl
  have hA := ticks_join hS hT'
  exact ⟨i+j+1,Nat.add_le_add_right (Nat.add_le_add hi hj) 1,f,a,b,ticks_join hA stop,
    hCount',hOther,hOut',hBinary,hKeep'⟩

end Patience.Orders.Query.StartStockDyadicTM2
