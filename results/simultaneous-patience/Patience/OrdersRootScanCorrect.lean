module
public import Patience.OrdersRootScanRefinement

/-! # Physical exhaustive rootRun Boolean from its four original words -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootScanMachine

open Patience.Orders

theorem one_site {a : ℕ} (m x y v : Word a)
    (t : Fin (2*a+1)) (left : ℕ) (acc : Bool) :
    ∃ k≤110*a+83,
      run k (ready (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) t (left+1) acc) =
      ready (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)
        (t+1) left (acc && (Gates.rootGate m x y v t).1) := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let vw := TernaryIterator.encode v
  let I := List.replicate t.val ()
  let c := ready mw xw yw vw t (left+1) acc
  let c1 := {c with phase := .copyIndex, remaining := List.replicate left ()}
  have e1 : step c=c1 := rfl
  let ic : StackFanoutMachine.Config Unit := ⟨.done,false,I,[],I,[]⟩
  let c2 := {c1 with phase := .gate, index := ic}
  obtain ⟨j,hj,ej⟩ := prepare_copy (5*I.length+2) c1 ic rfl (StackFanoutMachine.fanout_single I) rfl
  let bit := (Gates.rootGate m x y v t).1
  let z := RootGateMachine.finish mw xw yw vw I bit
  obtain ⟨n,hn,en⟩ := RootGateMachine.rootGate_input m x y v t
  obtain ⟨k,hk,ek⟩ := gate_until_done n c2 z rfl rfl en
  let c3 := gateWrite c2 z
  let a' := acc && bit
  let c4 := {c3 with phase := .drain .y, acc := a', gate := {c3.gate with out := []}}
  have e4 : step c3=c4 := rfl
  let l4 := (residual .y c4.gate).length+1
  let c5 := {c4 with gate := setResidual .y c4.gate [], phase := afterDrain .y}
  have e5 : run l4 c4=c5 := drain_current .y c4 rfl
  let l5 := (residual .yyLeft c5.gate).length+1
  let c6 := {c5 with gate := setResidual .yyLeft c5.gate [], phase := afterDrain .yyLeft}
  have e6 : run l5 c5=c6 := drain_current .yyLeft c5 rfl
  let l6 := (residual .yyRight c6.gate).length+1
  let c7 := {c6 with gate := setResidual .yyRight c6.gate [], phase := afterDrain .yyRight}
  have e7 : run l6 c6=c7 := drain_current .yyRight c6 rfl
  let l7 := (residual .mvLeft c7.gate).length+1
  let c8 := {c7 with gate := setResidual .mvLeft c7.gate [], phase := afterDrain .mvLeft}
  have e8 : run l7 c7=c8 := drain_current .mvLeft c7 rfl
  let l8 := (residual .mvRight c8.gate).length+1
  let c9 := {c8 with gate := setResidual .mvRight c8.gate [], phase := afterDrain .mvRight}
  have e9 : run l8 c8=c9 := drain_current .mvRight c8 rfl
  have e10 : step c9=ready mw xw yw vw (t.val+1) left a' := rfl
  refine ⟨1+j+k+1+l4+l5+l6+l7+l8+1,?_ ,?_⟩
  · have hm : mw.length=a := TernaryIterator.encode_length m
    have hy : yw.length=a := TernaryIterator.encode_length y
    have hv : vw.length=a := TernaryIterator.encode_length v
    have hI : I.length=t.val := List.length_replicate
    have h4 : l4=yw.length+1 := rfl
    have h5 : l5=(yw.drop (I.length+1)).length+1 := rfl
    have h6 : l6=(yw.drop (I.length+1)).length+1 := rfl
    have h7 : l7=(mw.drop (I.length+1)).length+1 := rfl
    have h8 : l8=(vw.drop (I.length+1)).length+1 := rfl
    simp only [List.length_drop] at h5 h6 h7 h8
    have ht := t.isLt
    omega
  · change run (1+j+k+1+l4+l5+l6+l7+l8+1) c=ready mw xw yw vw (t.val+1) left a'
    rw [run_add (1+j+k+1+l4+l5+l6+l7+l8) 1,
      run_add (1+j+k+1+l4+l5+l6+l7) l8,run_add (1+j+k+1+l4+l5+l6) l7,
      run_add (1+j+k+1+l4+l5) l6,run_add (1+j+k+1+l4) l5,
      run_add (1+j+k+1) l4,run_add (1+j+k) 1,run_add (1+j) k,run_add 1 j]
    have ec : run 1 c=c1 := e1
    rw [ec,ej]
    change run 1 (run l8 (run l7 (run l6 (run l5 (run l4 (run 1 (run k c2)))))))=_
    rw [ek]
    change run 1 (run l8 (run l7 (run l6 (run l5 (run l4 (run 1 c3))))))=_
    have e : run 1 c3=c4 := e4
    rw [e,e5,e6,e7,e8,e9]
    exact e10

def sites (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f i && sites f (i+1) n

def atIndex {a : ℕ} (m x y v : Word a) (i : ℕ) : Bool :=
  if h : i<2*a+1 then (Gates.rootGate m x y v ⟨i,h⟩).1 else true

def finish (m x y v : List K) (i : ℕ) (b : Bool) : Config :=
  {ready m x y v i 0 b with phase := .done, out := [b]}

/-- No branch depends on a false accumulator: this visits every index. -/
theorem scan_remaining {a : ℕ} (m x y v : Word a) (left i : ℕ) (h : i+left≤2*a+1) (acc : Bool) :
    ∃ k≤left*(110*a+83)+2,
      run k (ready (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) i left acc) =
      finish (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) (i+left) (acc && sites (atIndex m x y v) i left) := by
  induction left generalizing i acc with
  | zero =>
    refine ⟨2,by simp,?_⟩
    simp only [Nat.add_zero,sites,Bool.and_true]
    rfl
  | succ left ih =>
    have ht : i<2*a+1 := by omega
    let t : Fin (2*a+1) := ⟨i,ht⟩
    let bit := (Gates.rootGate m x y v t).1
    have hb : atIndex m x y v i=bit := dite_eq_left ht
    obtain ⟨j,hj,ej⟩ := one_site m x y v t left acc
    obtain ⟨k,hk,ek⟩ := ih (i+1) (by omega) (acc && bit)
    refine ⟨j+k,?_ ,?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [run_add,ej,ek]
      simp only [sites,hb,← Bool.and_assoc]
      congr 1
      omega

theorem sites_ofFn (f : ℕ → Bool) (i n : ℕ) :
    sites f i n=(List.ofFn (fun j : Fin n => f (i+j))).all id := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [sites,List.ofFn_succ,List.all_cons,ih (i+1)]
    simp only [id_eq,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 2
    congr 1
    funext j
    congr 1
    omega

theorem all_sites_eq {a : ℕ} (m x y v : Word a) :
    sites (atIndex m x y v) 0 (2*a+1)=(Gates.rootRun m x y v).1 := by
  rw [sites_ofFn,Gates.rootRun,Gates.scan_all,List.ofFn_eq_map,List.all_map]
  congr 1
  funext j
  simp only [Function.comp_apply,id_eq,Nat.zero_add]
  exact dite_eq_left j.isLt

/-- Actual end-to-end exhaustive source scan. No unary index or count is
assumed on input; all indices are physically derived from the words. -/
theorem rootRun_input {a : ℕ} (m x y v : Word a) :
    ∃ k≤(2*a+1)*(110*a+83)+6*a+5,
      run k (start (TernaryIterator.encode m) (TernaryIterator.encode x) (TernaryIterator.encode y) (TernaryIterator.encode v)) =
      finish (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v) (2*a+1) (Gates.rootRun m x y v).1 := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  let vw := TernaryIterator.encode v
  obtain ⟨k,hk,ek⟩ := scan_remaining m x y v (2*a+1) 0 (by omega) true
  have hws : xw.length=a := TernaryIterator.encode_length x
  have hinit : run (6*a+3) (start mw xw yw vw)=ready mw xw yw vw 0 (2*a+1) true := by
    simpa only [hws] using initialize_run mw xw yw vw
  refine ⟨6*a+3+k,by omega,?_⟩
  change run (6*a+3+k) (start mw xw yw vw)=_
  rw [run_add,hinit,ek]
  simp only [Nat.zero_add,Bool.true_and,all_sites_eq]

end Patience.Orders.FieldSearch.RootScanMachine
