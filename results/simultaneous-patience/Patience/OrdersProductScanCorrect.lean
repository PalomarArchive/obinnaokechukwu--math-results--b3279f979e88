module
public import Patience.OrdersProductScanRefinement

/-! # End-to-end physical productRun from canonical trit words -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductScanMachine

open Patience.Orders

theorem one_site {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (t : Fin (a+1)) (left : ℕ) (acc : Bool) :
    ∃ k≤32*a+45,
      run k (ready (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) t (left+1) acc) =
      ready (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) (t+1) left (acc && (Gates.prodGate w u v t).1) := by
  let ws := TernaryIterator.encode w
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let I := List.replicate t.val ()
  let c := ready ws xs ys t (left+1) acc
  let c1 := {c with phase := .copyIndex, remaining := List.replicate left ()}
  have e1 : step c=c1 := rfl
  let ic : StackFanoutMachine.Config Unit := ⟨.done,false,I,[],I,[]⟩
  let c2 := {c1 with phase := .gate, index := ic}
  obtain ⟨j,hj,ej⟩ := prepare_copy (5*I.length+2) c1 ic rfl (StackFanoutMachine.fanout_single I) rfl
  let bit := (Gates.prodGate w u v t).1
  let z := ProductGateFrame.siteEnd ws xs ys (t.val+1) bit
  obtain ⟨n,hn,en⟩ := ProductGateFrame.site_exact hd w u v t
  obtain ⟨k,hk,ek⟩ := gate_until_done n c2 z rfl rfl en
  let c3 := gateWrite c2 z
  let a' := acc && bit
  let c4 := {c3 with phase := .drainLeft, acc := a', gate := {c3.gate with out := []}}
  have e4 : step c3=c4 := rfl
  let sx := xs.drop (t.val+1)
  let sy := ys.drop (t.val+1)
  let base := paintRight (paintLeft c4 []) []
  let c5 := {paintRight base sy with phase := .drainRight}
  let c6 := {base with phase := .advance}
  have e5 : run (sx.length+1) c4=c5 := drain_left sx (paintRight base sy)
  have e6 : run (sy.length+1) c5=c6 := drain_right sy base
  have e7 : step c6=ready ws xs ys (t.val+1) left a' := rfl
  refine ⟨1+j+k+1+(sx.length+1)+(sy.length+1)+1,?_ ,?_⟩
  · have hxs : xs.length=d := TernaryIterator.encode_length u
    have hys : ys.length=a-d := TernaryIterator.encode_length v
    have hI : I.length=t.val := List.length_replicate
    have hsx : sx.length≤xs.length := by simp [sx]
    have hsy : sy.length≤ys.length := by simp [sy]
    have ht := t.isLt
    omega
  · change run (1+j+k+1+(sx.length+1)+(sy.length+1)+1) c=ready ws xs ys (t.val+1) left a'
    rw [run_add (1+j+k+1+(sx.length+1)+(sy.length+1)) 1,
      run_add (1+j+k+1+(sx.length+1)) (sy.length+1),
      run_add (1+j+k+1) (sx.length+1),
      run_add (1+j+k) 1,run_add (1+j) k,run_add 1 j]
    have ec : run 1 c=c1 := e1
    rw [ec,ej]
    change run 1 (run (sy.length+1) (run (sx.length+1) (run 1 (run k c2))))=_
    rw [ek]
    change run 1 (run (sy.length+1) (run (sx.length+1) (run 1 c3)))=_
    have e : run 1 c3=c4 := e4
    rw [e,e5,e6]
    exact e7

def sites (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f i && sites f (i+1) n

def atIndex {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) (i : ℕ) : Bool :=
  if h : i<a+1 then (Gates.prodGate w u v ⟨i,h⟩).1 else true

def finish (w u v : List K) (i : ℕ) (b : Bool) : Config :=
  {ready w u v i 0 b with phase := .done, out := [b]}

/-- No branch depends on a false accumulator: this visits every index. -/
theorem scan_remaining {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (left i : ℕ) (h : i+left≤a+1) (acc : Bool) :
    ∃ k≤left*(32*a+45)+2,
      run k (ready (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) i left acc) =
      finish (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) (i+left) (acc && sites (atIndex w u v) i left) := by
  induction left generalizing i acc with
  | zero =>
    refine ⟨2,by simp,?_⟩
    simp only [Nat.add_zero,sites,Bool.and_true]
    rfl
  | succ left ih =>
    have ht : i<a+1 := by omega
    let t : Fin (a+1) := ⟨i,ht⟩
    let bit := (Gates.prodGate w u v t).1
    have hb : atIndex w u v i=bit := dite_eq_left ht
    obtain ⟨j,hj,ej⟩ := one_site hd w u v t left acc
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

theorem all_sites_eq {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) :
    sites (atIndex w u v) 0 (a+1)=(Gates.productRun w u v).1 := by
  rw [sites_ofFn,Gates.productRun,Gates.scan_all,List.ofFn_eq_map,List.all_map]
  congr 1
  funext j
  simp only [Function.comp_apply,id_eq,Nat.zero_add]
  exact dite_eq_left j.isLt

/-- Actual end-to-end exhaustive source scan. No unary index or count is
assumed on input; all indices are physically derived from the words. -/
theorem productRun_input {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) :
    ∃ k≤(a+1)*(32*a+45)+5*a+5,
      run k (start (TernaryIterator.encode w) (TernaryIterator.encode u) (TernaryIterator.encode v)) =
      finish (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) (a+1) (Gates.productRun w u v).1 := by
  let ws := TernaryIterator.encode w
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  obtain ⟨k,hk,ek⟩ := scan_remaining hd w u v (a+1) 0 (by omega) true
  have hws : ws.length=a := TernaryIterator.encode_length w
  have hinit : run (5*a+3) (start ws xs ys)=ready ws xs ys 0 (a+1) true := by
    simpa only [hws] using initialize_run ws xs ys
  refine ⟨5*a+3+k,by omega,?_⟩
  change run (5*a+3+k) (start ws xs ys)=_
  rw [run_add,hinit,ek]
  simp only [Nat.zero_add,Bool.true_and,all_sites_eq]

end Patience.Orders.FieldSearch.ProductScanMachine
