module
public import Patience.OrdersRecipeReserveDescentTM2
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveDescentTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

private theorem lifted_node {j w : ℕ} (t : List Bool)
    (tail full : List (Option Bool)) (v : Register) (a : Bool) (k : ℕ)
    (exe : Ticks (TM2.step RecipeReserveNodeTM2.machine) k
      (RecipeReserveNodeTM2.initial (List.replicate j ()) t tail v)
      (⟨none,some a,parked j t w full a⟩ : RecipeReserveNodeTM2.Cfg)) :
    Ticks (TM2.step machine) k (initial (List.replicate j ()) t tail v)
      ⟨some (.clear a 0),some a,parked j t w full a⟩ := by
  let src := RecipeReserveNodeTM2.initial (List.replicate j ()) t tail v
  let tgt := initial (List.replicate j ()) t tail v
  have h0 : Related layout Phase.node (fun r => .clear (r.getD false) 0) src tgt := by
    refine ⟨rfl,rfl,?_⟩
    change project layout src.stk=src.stk
    exact frame_project _
  obtain ⟨s,hS,hP,_⟩ := @halt_to_next _ _ _ _ _ _ _ _ _ layout Phase.node
    (fun r => .clear (r.getD false) 0) RecipeReserveNodeTM2.machine machine
    (fun _ => rfl) k src (some a) (parked j t w full a) exe tgt h0
  have he := (frame_project s).symm.trans hP
  exact congrArg (fun f : Stacks => (⟨some (.clear a 0),some a,f⟩ : Cfg)) he ▸ hS

private theorem original_node_spec {j w : ℕ} (t : List Bool) (ht : t.length=w)
    (tail : List (Option Bool)) (hf : baseFactor j^12<2^w) (v : Register) :
    let full := RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail
    ∃ k≤RecipeReserveNodeTM2.price j w, ∃ a,
      Ticks (TM2.step RecipeReserveNodeTM2.machine) k
        (RecipeReserveNodeTM2.initial (List.replicate j ()) t tail v)
        (⟨none,some a,parked j t w full a⟩ : RecipeReserveNodeTM2.Cfg) := by
  unfold parked
  exact RecipeReserveNodeTM2.encoded_push t ht tail hf v

private theorem join_boundary {j w : ℕ} (t : List Bool) (tail full : List (Option Bool))
    (v : Register) (a : Bool) (k : ℕ)
    (exe : Ticks (TM2.step RecipeReserveNodeTM2.machine) k
      (RecipeReserveNodeTM2.initial (List.replicate j ()) t tail v)
      (⟨none,some a,parked j t w full a⟩ : RecipeReserveNodeTM2.Cfg)) :
    Ticks (TM2.step machine) (k+(6*w+10)) (initial (List.replicate j ()) t tail v)
      ⟨none,none,clean (List.replicate j ()) t full⟩ := by
  let mid : Cfg := ⟨some (.clear a 0),some a,parked j t w full a⟩
  have hm : Ticks (TM2.step machine) k (initial (List.replicate j ()) t tail v) mid :=
    lifted_node (j := j) (w := w) t tail full v a k exe
  have hc : Ticks (TM2.step machine) (6*w+10) mid ⟨none,none,clean (List.replicate j ()) t full⟩ :=
    encoded_cleanup a j w t full (some a)
  exact ticks_join hm hc

theorem encoded_descent {j w : ℕ} (t : List Bool) (ht : t.length=w)
    (tail : List (Option Bool)) (hf : baseFactor j^12<2^w) (v : Register) :
    ∃ n≤price j w, Ticks (TM2.step machine) n (initial (List.replicate j ()) t tail v)
      ⟨none,none,clean (List.replicate j ()) t (RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail)⟩ := by
  let full := RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail
  obtain ⟨k,hk,a,hK⟩ := original_node_spec (j := j) (w := w) t ht tail hf v
  have hm := join_boundary (j := j) (w := w) t tail full v a k hK
  have hb : k+(6*w+10)≤price j w := by
    unfold price
    omega
  change ∃ n≤price j w, Ticks (TM2.step machine) n (initial (List.replicate j ()) t tail v)
    (⟨none,none,clean (List.replicate j ()) t full⟩ : Cfg)
  exact ⟨k+(6*w+10),hb,hm⟩

end Patience.Orders.Query.RecipeReserveDescentTM2
