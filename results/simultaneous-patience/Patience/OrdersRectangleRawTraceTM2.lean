module
public import Patience.OrdersRectangleGeometryTraceTM2
public import Patience.OrdersRectanglePayoffSemantics

/-! # Original raw rectangle endpoints through exact ordered physical trace. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleGeometryTraceTM2
open Turing Patience.TourBorder Patience.TourOracle Patience.Orders.Binary
open Patience.Orders.Binary.StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

set_option maxHeartbeats 430000 in
theorem large_trace {A w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hRank : rank<2^w) (hp : 0<rank) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let N := min m n
    let R := Query.cap (N-rank+1)
    let W := W (lastLevel A R+1) R
    let r := width (recipe A R)
    let p := RecipeNumberedGeometryMachine.pads N r
    let hfit : r*r+r+3≤N := (side_fits A (N-rank+1) (by omega)
      (RectangleRawPreparedTM2.cap_positive hL)).trans (by omega)
    let x := (actionIndex (r-1) p).symm
          ((⟨i,hi⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm)
    let y := (actionIndex (r-1) p).symm
          ((⟨j,hj⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm)
    ∃ k≤price A w, ∃ z f a b d t, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (.done f a b d),z,t⟩ ∧
      records a b d t=(trace x y).map (RecipeTourFirstReadMachine.encode w) ∧
      a=RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction x)) ∧
      b=RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction y)) ∧
      scoreFirst t false=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction x)) ∧
      scoreSecond t false=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction x)) ∧
      scoreFirst t true=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction y)) ∧
      scoreSecond t true=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction y)) ∧
      t quantum=bits w q ∧ t template=List.replicate W false ∧
      t prepared=TensorStreamMachine.prepared W (recipe A R) ∧
      (t prepared).length≤ChosenPreparedStreamTM2.sizeBound A (w+8) := by
  intro N R W r p hfit x y
  obtain ⟨k,hk,f,a,b,s,E,_,HStream,HSize,HT,_,HOrder,HQ,Hx,Hy,_⟩ :=
    RectanglePayoffHeadTM2.large_geometry (A := A) hm hn hRank hp hi hj hL q v
  have hx : RecipePreparedActionCopiesTM2.original f false a (project RectanglePreparedGeometryTM2.geoLayout s)=
      RecipeLabelMachine.encode w (rawAction x) := Hx
  have hy : RecipePreparedActionCopiesTM2.original f true b (project RectanglePreparedGeometryTM2.geoLayout s)=
      RecipeLabelMachine.encode w (rawAction y) := Hy
  let g := project RectanglePreparedGeometryTM2.geoLayout s
  have hA : a=RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction x)) :=
    (RecipePreparedActionCopiesTM2.original_kind f false a g).symm.trans (congrArg _ hx)
  have hB : b=RecipeActionCopyTM2.kind (RecipeLabelMachine.encode w (rawAction y)) :=
    (RecipePreparedActionCopiesTM2.original_kind f true b g).symm.trans (congrArg _ hy)
  have hN : N<2^w := (min_le_left ..).trans_lt hm
  have hT : 23≤N-rank+1 := hL
  have hw : 3<2^w := by omega
  have hr : r<2^w := (show r≤N by omega).trans_lt hN
  have hEq : r-1+1=r := Nat.sub_add_cancel (width_pos (recipe A R))
  have hxF : RecipeTourTraceMachine.fits r (rawAction x) := (congrArg (fun d => RecipeTourTraceMachine.fits d (rawAction x)) hEq).mp (RecipeTypedOracleTranscript.labelFits x)
  have hyF : RecipeTourTraceMachine.fits r (rawAction y) := (congrArg (fun d => RecipeTourTraceMachine.fits d (rawAction y)) hEq).mp (RecipeTypedOracleTranscript.labelFits y)
  obtain ⟨l,hl,z,d,t,T,HS,HF₀,HS₀,HF₁,HS₁,Hq,Ht,Hp⟩ :=
    copied_then_trace (A := A) f a b s (rawAction x) (rawAction y) hx hy HOrder hr hxF hyF hw (some false)
  have hTrace := (rawTraceRun_spec hw (lt_of_eq_of_lt hEq hr) x y).1
  have hR : RecipeTourTraceMachine.source w r (rawAction x) (rawAction y)=
      (trace x y).map (RecipeTourFirstReadMachine.encode w) := by
    unfold RecipeTourTraceMachine.source
    have e := congrArg (fun d => (rawTraceRun w d (rawAction x) (rawAction y)).1) hEq.symm
    rw [e,hTrace]
  have HE : Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
    ⟨some (.head (.large f a b)),some false,expand s⟩ := lifted_head E
  have HAL := ticks_join HE T
  refine ⟨k+l,?_,z,f,a,b,d,t,HAL,HS.trans hR,hA,hB,HF₀,HS₀,HF₁,HS₁,?_,?_,?_,?_⟩
  · unfold price
    omega
  · exact Hq.trans ((List.map_id _).symm.trans HQ)
  · exact Ht.trans HT
  · exact Hp.trans HStream
  · rw [Hp]
    exact HSize

end Patience.Orders.Query.RectangleGeometryTraceTM2
