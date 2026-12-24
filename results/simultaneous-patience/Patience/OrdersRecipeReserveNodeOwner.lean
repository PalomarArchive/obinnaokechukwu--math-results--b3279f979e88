module
public import Patience.OrdersRecipeReserveNodePush

/-! # Exact reusable bank frame of one genuine reserve node push
Refine the actual prior output observation to its exact parked owners.
This is a proof-only refinement of the same checked transition graph,
not another reserve evaluator or extra unaccounted computation. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveNodeOwner

open Patience.Orders.Binary
open RecipeBaseFactorMachine

def baseEnd (w j : ℕ) (t : Word) : RecipeBaseFactorMachine.Config :=
  let b := 3^(2*j+3)
  let a := b+1
  .done ⟨List.replicate j (),List.replicate 2 (),t⟩ (bits w 3)
    (keep ⟨bits w b,bits w 1,[],[],bits w a⟩)
    ⟨bits w a,bits w 4,[],[],bits w (4*a)⟩

def archive (w j : ℕ) (t : Word) : RecipeReserveLeafMachine.Archive :=
  let b := 3^(2*j+3)
  let a := b+1
  ⟨⟨List.replicate j (),List.replicate 2 (),t⟩,bits w 3,
    keep ⟨bits w b,bits w 1,[],[],bits w a⟩,
    keep ⟨bits w a,bits w 4,[],[],bits w (4*a)⟩⟩

theorem physical_baseFactor_banks {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : baseFactor j<2^w) :
    ∃ ticks≤RecipeBaseFactorMachine.price w j,
      RecipeBaseFactorMachine.run ticks (.seed0 (List.replicate j ()) t)=baseEnd w j t := by
  let e := 2*j+3
  let b := 3^e
  let a := b+1
  let jn := List.replicate j ()
  let u := List.replicate 2 ()
  let exp := List.replicate e ()
  let p : Held := ⟨jn,u,t⟩
  have hval : baseFactor j=4*a := by unfold baseFactor a b e; congr 2
  have hf : 4*a<2^w := by rwa [hval] at h
  have hb : b<2^w := by change 4*(b+1)<2^w at hf; omega
  have ha : a<2^w := by omega
  have hpos : 0<b := by dsimp [b]; positivity
  have h4 : 4<2^w := by change 4*(b+1)<2^w at hf; omega
  have h3 : 3<2^w := by omega
  have e0 : run 2 (.seed0 jn t)=.exponent t (RecipeWorkspaceTapeMachine.start jn u) := rfl
  have w0 := exponent_lift t _ _ _ (RecipeWorkspaceTapeMachine.input j 2)
  have e1 : step (.exponent t ⟨.done,jn,u,[],[],List.replicate (j*2+5) ()⟩)=
    .trim2 jn u (List.replicate (j*2+5) ()) t := rfl
  have e2 : step (.trim2 jn u (List.replicate (j*2+5) ()) t)=
      .trim1 jn u (()::exp) t := by
    rw [show j*2+5=e+1+1 by unfold e; omega]
    rfl
  have e3 : step (.trim1 jn u (()::exp) t)=.literal jn u exp (SpanWordTransformMachine.start (.literal 3) t) := rfl
  have hl := SpanWordTransformMachine.literal_input 3 t
  rw [ht] at hl
  have h1 := literal_lift jn u exp _ _ _ hl
  have e4 : step (.literal jn u exp ⟨.done,t,[],[],bits w 3⟩)=
    .power p (RecipePowerMachine.start exp (bits w 3)) := rfl
  have hp := RecipePowerMachine.physical_powW (n := e) h3 (by decide : 0<3) hb
  rw [powW_spec w 3 e (by decide) h3 hb] at hp
  have h2 := power_lift p _ _ _ hp
  have e5 : step (.power p (.done (bits w 3) (bits w b)))=.add p (bits w 3)
    (CapArithmeticMachine.start .add1 (bits w b)) := rfl
  have h3' := add_lift p (bits w 3) _ _ _ (CapArithmeticMachine.physical_add1 ha)
  let r : CapArithmeticMachine.Result := ⟨bits w b,bits w 1,[],[],bits w a⟩
  have e6 : step (.add p (bits w 3) (.done r))=
    .scale p (bits w 3) (keep r) (CapArithmeticMachine.start .scale4 (bits w a)) := rfl
  have h4' := scale_lift p (bits w 3) (keep r) _ _ _ (CapArithmeticMachine.physical_scale4 h4 ha hf)
  let out : CapArithmeticMachine.Result := ⟨bits w a,bits w 4,[],[],bits w (4*a)⟩
  have e7 : step (.scale p (bits w 3) (keep r) (.done out))=
    .done p (bits w 3) (keep r) out := rfl
  have hs := join (join (join (join (show Within 2 _ _ from ⟨2,le_rfl,e0⟩) w0) (one e1)) (one e2)) (one e3)
  have hm := join (join (join (join (join (join hs h1) (one e4)) h2) (one e5)) h3') (one e6)
  obtain ⟨ticks,hk,he⟩ := join (join hm h4') (one e7)
  refine ⟨ticks,?_,by rw [he]; rfl⟩
  simp only [SpanWordTransformMachine.price] at hk
  unfold RecipeBaseFactorMachine.price
  change ticks≤RecipeWorkspaceTapeMachine.price j 2+RecipePowerMachine.price w e+20*w^2+62*w+36
  omega

theorem physical_leaf_banks {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : baseFactor j^12<2^w) :
    RecipeReserveLeafMachine.Within (RecipeReserveLeafMachine.price w j)
      (RecipeReserveLeafMachine.start (List.replicate j ()) t)
      (.power (archive w j t) (.done (bits w (baseFactor j)) (bits w (baseFactor j^12)))) := by
  let a := baseFactor j
  have ha : 0<a := by unfold a baseFactor; positivity
  have hfit : a<2^w := (Nat.le_self_pow (by decide : 12≠0) a).trans_lt h
  obtain ⟨k,hk,he⟩ := physical_baseFactor_banks t ht hfit
  obtain ⟨i,hi,eh⟩ := RecipeReserveLeafMachine.base_lift k _ _ he
  have h0 : RecipeReserveLeafMachine.Within (RecipeBaseFactorMachine.price w j)
      (RecipeReserveLeafMachine.start (List.replicate j ()) t) (.base (baseEnd w j t)) :=
    ⟨i,hi.trans hk,eh⟩
  have e : RecipeReserveLeafMachine.step (.base (baseEnd w j t))=
      .seed 12 (bits w a) (archive w j t) [] := rfl
  have hs : RecipeReserveLeafMachine.Within 13 (.seed 12 (bits w a) (archive w j t) [])
      (.power (archive w j t) (RecipePowerMachine.start (List.replicate 12 ()) (bits w a))) :=
    ⟨13,le_rfl,RecipeReserveLeafMachine.actual_twelve_pushes _ _⟩
  have hp := RecipePowerMachine.physical_powW (n := 12) hfit ha h
  rw [powW_spec w a 12 ha hfit h] at hp
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨y,hy,he'⟩ := RecipeReserveLeafMachine.join
    (RecipeReserveLeafMachine.join h0 (RecipeReserveLeafMachine.one e)) hs
  refine ⟨y+x,?_,?_⟩
  · unfold RecipeReserveLeafMachine.price
    omega
  · rw [RecipeReserveLeafMachine.run_add,he',RecipeReserveLeafMachine.power_run,hp]

theorem physical_packed_banks {w j : ℕ} (t : Word) (ht : t.length=w)
    (tail : RecipeReserveReturnStack.Stack) (h : baseFactor j^12<2^w) :
    RecipeReserveNodePush.Within (RecipeReserveNodePush.price w j)
      (RecipeReserveNodePush.start (List.replicate j ()) t tail)
      (.store (archive w j t) (bits w (baseFactor j))
        ⟨.done,[],RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail⟩) := by
  obtain ⟨k,hk,hq⟩ := physical_leaf_banks t ht h
  obtain ⟨i,hi,he⟩ := RecipeReserveNodePush.compute_lift tail k _ _ hq
  have hs : RecipeReserveNodePush.Within (RecipeReserveLeafMachine.price w j)
      (RecipeReserveNodePush.start (List.replicate j ()) t tail) _ := ⟨i,hi.trans hk,he⟩
  have e : RecipeReserveNodePush.step
      (.compute tail (.power (archive w j t) (.done (bits w (baseFactor j)) (bits w (baseFactor j^12)))))=
      .store (archive w j t) (bits w (baseFactor j)) ⟨.mark,bits w (baseFactor j^12),tail⟩ := rfl
  have hpop := RecipeReserveReturnStack.physical_push (bits w (baseFactor j^12)) tail
  simp only [bits_length] at hpop
  have hf : RecipeReserveNodePush.Within (2*w+2)
      (.store (archive w j t) (bits w (baseFactor j)) ⟨.mark,bits w (baseFactor j^12),tail⟩) _ :=
    ⟨_,le_rfl,by rw [RecipeReserveNodePush.store_run,hpop]⟩
  have hb : RecipeReserveLeafMachine.price w j+1+(2*w+2)=RecipeReserveNodePush.price w j := by
    unfold RecipeReserveNodePush.price; omega
  simpa only [hb] using RecipeReserveNodePush.join
    (RecipeReserveNodePush.join hs (RecipeReserveNodePush.one e)) hf

end Patience.Orders.Query.RecipeReserveNodeOwner
