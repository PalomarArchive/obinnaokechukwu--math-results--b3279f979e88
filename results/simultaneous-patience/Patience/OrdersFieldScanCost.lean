module
public import Patience.OrdersFieldGates

/-! # Verified work of the finite-field scanning circuit
The charged work counts constituent Boolean gates on ternary coefficients,
plus one Boolean gate per scan combination. The address and scan control
costs are not included here. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.Gates

def scan {α : Type*} (op : Bool → Bool → Bool) (start : Bool) (f : α → Bool × ℕ) :
    List α → Bool × ℕ
  | [] => (start,0)
  | x::xs =>
    let y := f x; let z := scan op start f xs
    (op y.1 z.1,y.2+z.2+1)

theorem scan_all {α : Type*} (f : α → Bool × ℕ) (xs : List α) :
    (scan (· && ·) true f xs).1=xs.all (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan,ih]

theorem scan_any {α : Type*} (f : α → Bool × ℕ) (xs : List α) :
    (scan (· || ·) false f xs).1=xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan,ih]

theorem scan_bound {α : Type*} (op) (b) (f : α → Bool × ℕ) (xs : List α) (k : ℕ)
    (h : ∀ x ∈ xs,(f x).2≤k) : (scan op b f xs).2 ≤ xs.length*(k+1) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [scan,List.length_cons,Nat.add_mul,one_mul]; omega

def prodGate {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) (t : Fin (a+1)) : Bool × ℕ :=
  let z := coeffRun (monicCoeff u) (monicCoeff v) t (t+1)
  (eval (wire (monicCoeff w t) z.1) eq,z.2+count eq)

def productRun {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) : Bool × ℕ :=
  scan (· && ·) true (prodGate w u v) (List.finRange (a+1))

theorem productRun_spec {a d : ℕ} (w : Word a) (u : Word d) (v : Word (a-d)) :
    (productRun w u v).1=isProduct w u v ∧ (productRun w u v).2 ≤ (a+1)*((a+1)*24+12) := by
  constructor
  · apply Bool.eq_iff_iff.mpr; simp [productRun,scan_all,List.all_eq_true,prodGate,coeff_run_full,eq_correct,isProduct]
  · apply (scan_bound _ _ _ _ ((a+1)*24+11) ?_).trans
    · simp
    · intro t _; simp only [prodGate,coeff_run_full,eq_price]
      have := t.isLt; omega

def rootGate {a : ℕ} (m x y v : Word a) (i : Fin (2*a+1)) : Bool × ℕ :=
  let b := coeffRun (lower y) (lower y) i (i+1)
  let c := coeffRun (monicCoeff m) (lower v) i (i+1)
  let d := decode (run add (lower x i) c.1)
  (eval (wire b.1 d) eq,b.2+c.2+price add+count eq)

def rootRun {a : ℕ} (m x y v : Word a) : Bool × ℕ :=
  scan (· && ·) true (rootGate m x y v) (List.finRange (2*a+1))

theorem rootRun_spec {a : ℕ} (m x y v : Word a) :
    (rootRun m x y v).1=squareWitness m x y v ∧
      (rootRun m x y v).2 ≤ (2*a+1)*((2*a+1)*48+30) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [rootRun,scan_all,List.all_eq_true,rootGate,coeff_run_full,add_correct,decode_encode,eq_correct,squareWitness]
  · apply (scan_bound _ _ _ _ ((2*a+1)*48+29) ?_).trans
    · simp
    · intro t _; simp only [rootGate,coeff_run_full,add_price,eq_price]
      have := t.isLt; omega

def squareRun {a : ℕ} (m x : Word a) : Bool × ℕ :=
  scan (· || ·) false (fun y => scan (· || ·) false (rootRun m x y) (words a)) (words a)

theorem squareRun_spec {a : ℕ} (m x : Word a) :
    (squareRun m x).1=squareBit m x ∧
    (squareRun m x).2 ≤ 3^a*(3^a*((2*a+1)*((2*a+1)*48+30)+1)+1) := by
  constructor
  · simp only [squareRun,scan_any,(rootRun_spec _ _ _ _).1,squareBit]
  · unfold squareRun
    apply (scan_bound _ _ _ _ (3^a*((2*a+1)*((2*a+1)*48+30)+1)) ?_).trans
    · simp [words_length]
    · intro y _
      simpa [words_length] using scan_bound (· || ·) false (rootRun m x y) (words a) _
        (fun t _ => (rootRun_spec m x y t).2)

end Patience.Orders.FieldSearch.Gates
