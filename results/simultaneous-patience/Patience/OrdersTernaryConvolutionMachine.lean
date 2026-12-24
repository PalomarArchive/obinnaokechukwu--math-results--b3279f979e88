module
public import Patience.OrdersFieldGates

/-! # Physical serial multiply-add for one ternary convolution coefficient

This machine consumes forward and reverse coefficient streams. It performs
exactly the existing multiply/add rail operations on one pair at a time.
Stream selection, padding and reversing are not part of this module. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryConvolutionMachine

inductive Control where
  | left (acc : K)
  | right (acc x : K)
  | emit (acc : K)
  | done
  | mismatch
deriving DecidableEq, Repr

def controlCode : Control → Fin 5 × K × K
  | .left a => (0,a,0)
  | .right a x => (1,a,x)
  | .emit a => (2,a,0)
  | .done => (3,0,0)
  | .mismatch => (4,0,0)

theorem controlCode_injective : Function.Injective controlCode := by
  intro s t h
  cases s <;> cases t <;> simp_all [controlCode,Prod.ext_iff]

instance : Finite Control := Finite.of_injective controlCode controlCode_injective

structure Config where
  pc : Control
  xs : List K
  ys : List K
  output : List K
deriving DecidableEq, Repr

def digit (acc x y : K) : K :=
  Gates.decode (Gates.run Gates.add acc (Gates.decode (Gates.run Gates.mul x y)))

/-- Every move pops one symbol, tests a stack for emptiness, or pushes
one symbol. The digit operation is a fixed finite-control lookup. -/
def step (c : Config) : Config :=
  match c.pc with
  | .left a =>
    match c.xs with
    | [] => { c with pc := .emit a }
    | x::xs => { c with pc := .right a x, xs }
  | .right a x =>
    match c.ys with
    | [] => { c with pc := .mismatch }
    | y::ys => { c with pc := .left (digit a x y), ys }
  | .emit a =>
    match c.ys with
    | [] => { c with pc := .done, output := a::c.output }
    | _::_ => { c with pc := .mismatch }
  | .done | .mismatch => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (xs ys : List K) : Config := ⟨.left 0,xs,ys,[]⟩

/-- Exact prefix invariant: stream heads hold the next indexed term. The
machine has consumed precisely a prefix of the original Gate recurrence. -/
theorem run_prefix (u v : ℕ → K) (t p : ℕ) :
    ∀ (n : ℕ) (tailX tailY out : List K),
      run (2*n)
        ⟨.left (Gates.coeffRun u v t p).1,
          List.ofFn (fun i : Fin n => u (p+i))++tailX,
          List.ofFn (fun i : Fin n => v (t-(p+i)))++tailY,out⟩ =
        ⟨.left (Gates.coeffRun u v t (p+n)).1,tailX,tailY,out⟩ := by
  intro n
  induction n generalizing p with
  | zero => intro tailX tailY out; simp [run]
  | succ n ih =>
    intro tailX tailY out
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [Fin.val_zero,Nat.add_zero,List.cons_append]
    rw [show 2*(n+1)=2+2*n by omega,run_add]
    change run (2*n)
      ⟨.left (digit (Gates.coeffRun u v t p).1 (u p) (v (t-p))),
        List.ofFn (fun i : Fin n => u (p+i.succ.val))++tailX,
        List.ofFn (fun i : Fin n => v (t-(p+i.succ.val)))++tailY,out⟩ = _
    have hX : (fun i : Fin n => u (p+i.succ.val)) = (fun i : Fin n => u (p+1+i)) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    have hY : (fun i : Fin n => v (t-(p+i.succ.val))) =
        (fun i : Fin n => v (t-(p+1+i))) := by
      funext i
      have e : p+i.succ.val=p+1+i.val := by simp only [Fin.val_succ]; omega
      rw [e]
    rw [hX,hY,show p+(n+1)=p+1+n by omega]
    exact ih (p+1) tailX tailY out

/-- The requested coefficient on already selected streams. The countdown
length, including zero padding and the final term, is exactly `t+1`. -/
theorem coefficient_stream (u v : ℕ → K) (t : ℕ) :
    run (2*(t+1)+2)
      (start (List.ofFn (fun i : Fin (t+1) => u i))
        (List.ofFn (fun i : Fin (t+1) => v (t-i)))) =
      ⟨.done,[],[],[(Gates.coeffRun u v t (t+1)).1]⟩ := by
  rw [run_add]
  have h := run_prefix u v t 0 (t+1) [] [] []
  simp only [List.append_nil,Nat.zero_add] at h
  change run 2 (run (2*(t+1)) (start _ _)) = _
  have e : (Gates.coeffRun u v t 0).1 = 0 := rfl
  rw [e] at h
  rw [start,h]
  rfl

theorem product_stream (u v : ℕ → K) (t : ℕ) :
    run (2*(t+1)+2)
      (start (List.ofFn (fun i : Fin (t+1) => u i))
        (List.ofFn (fun i : Fin (t+1) => v (t-i)))) =
      ⟨.done,[],[],[productCoeff u v t]⟩ := by
  rw [coefficient_stream,Gates.coeff_run_full]

end Patience.Orders.FieldSearch.TernaryConvolutionMachine
