module
public import Patience.OrdersModulusDegreeSite

/-! # Exact Boolean of the exhaustive testRun degree driver -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ModulusDegreeMachine

def sites (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f i && sites f (i+1) n

def atIndex {a : ℕ} (w : Word a) (i : ℕ) : Bool :=
  if h : i<a then (Gates.splitRun w ⟨i,h⟩).1 else true

def finish (w : List K) (i : ℕ) (b : Bool) : Config :=
  {ready w i 0 b with phase := .done, out := [b]}

/-- No branch depends on a false accumulator: this visits every index. -/
theorem scan_remaining {a : ℕ} (w : Word a) (left i : ℕ) (h : i+left≤a) (acc : Bool) :
    ∃ k≤left*degreePrice a+2,
      run k (ready (TernaryIterator.encode w) i left acc) =
      finish (TernaryIterator.encode w) (i+left) (acc && sites (atIndex w) i left) := by
  induction left generalizing i acc with
  | zero =>
    refine ⟨2,by simp,?_⟩
    simp only [Nat.add_zero,sites,Bool.and_true]
    rfl
  | succ left ih =>
    have ht : i<a := by omega
    let t : Fin a := ⟨i,ht⟩
    let bit := (Gates.splitRun w t).1
    have hb : atIndex w i=bit := dite_eq_left ht
    obtain ⟨j,hj,ej⟩ := run_degree w t left acc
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

theorem all_sites_eq {a : ℕ} (w : Word a) :
    sites (atIndex w) 0 a=(Gates.testRun w).1 := by
  rw [sites_ofFn,Gates.testRun,Gates.scan_all,List.ofFn_eq_map,List.all_map]
  congr 1
  funext j
  simp only [Function.comp_apply,id_eq,Nat.zero_add]
  exact dite_eq_left j.isLt

/-- Exact actual Gates.testRun first component from only a canonical
target word. Visits every source degree, including zero if a>0. The
output retains w and the completed unary degree counter, with all
persistent scratch physically empty. -/
theorem testRun_input {a : ℕ} (w : Word a) :
    ∃ k≤a*degreePrice a+5*a+4,
      run k (start (TernaryIterator.encode w)) =
      finish (TernaryIterator.encode w) a (Gates.testRun w).1 := by
  let ws := TernaryIterator.encode w
  obtain ⟨k,hk,ek⟩ := scan_remaining w a 0 (by omega) true
  have hw : ws.length=a := TernaryIterator.encode_length w
  have hi : run (5*a+2) (start ws)=ready ws 0 a true := by
    simpa only [hw] using initialize_run ws
  refine ⟨5*a+2+k,by omega,?_⟩
  change run (5*a+2+k) (start ws)=_
  rw [run_add,hi,ek]
  simp only [Nat.zero_add,Bool.true_and,all_sites_eq]

end Patience.Orders.FieldSearch.ModulusDegreeMachine
