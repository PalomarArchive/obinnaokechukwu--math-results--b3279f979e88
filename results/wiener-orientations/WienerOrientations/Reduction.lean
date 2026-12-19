module

public import WienerOrientations.Machine

@[expose] public section

/-! Realization of the emitted finite-graph construction by a single fixed
word program for each requested girth. -/
namespace WienerOrientations.Word
open Encoding
set_option autoImplicit false

noncomputable def output (g : ℕ) (c : CutInput) : GraphInput :=
  let s := lengthFor g
  let G := readGraph (emit c.e s)
  ⟨size c.n c.m s, G, Classical.decRel _, target s c.k⟩

def reductionCode (g : ℕ) : Cmd :=
  let s := lengthFor g
  .matrix (Emitter.sizeCode s) (Emitter.thresholdCode s) (Emitter.adjacencyCode s)

private def reductionBudget (s : ℕ) : Budget :=
  .add (.add .size (.mul (.const (s+1)) .size)) (.const 2)

private theorem target_fits {n m s : ℕ} (hs : 3 ≤ s) (k : Fin (m+1)) :
    target s k ≤ (size n m s)^3 := by
  by_cases h : m = 0
  · simp [target, h]
  have hmul : 2*m ≤ (s-1)*m := Nat.mul_le_mul_right _ (by omega)
  have hN : 2 ≤ size n m s := by unfold size; rw [Nat.mul_comm]; omega
  have ht : (s+2)*m ≤ (4*(s-1))*m := Nat.mul_le_mul_right _ (by omega)
  have h4 : (4*(s-1))*m ≤ 4 * size n m s := by
    rw [Nat.mul_assoc, Nat.mul_comm (s-1) m]
    exact Nat.mul_le_mul_left _ (by unfold size; omega)
  have hsq : 4 ≤ (size n m s)^2 := by
    exact Nat.pow_le_pow_left hN 2
  calc
    target s k ≤ (s+2)*m := by unfold target; rw [Nat.add_mul]; omega
    _ ≤ (4*(s-1))*m := ht
    _ ≤ 4 * size n m s := h4
    _ ≤ (size n m s)^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ hsq

private theorem order_fits (n m s : ℕ) :
    size n m s ≤ (s+1)*(n+m) := by
  have h1 := Nat.mul_le_mul_left m (Nat.sub_le s 1)
  have h2 := Nat.mul_le_mul_right s (show m ≤ n+m by omega)
  unfold size
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s (n+m)]
  omega

private theorem cell (g : ℕ) (c : CutInput) (x y : Fin (output g c).n) :
    eval c.m (Emitter.input c.e c.k) (Emitter.registers x.val y.val)
      (Emitter.adjacencyCode (lengthFor g)) =
      @ite ℕ ((output g c).G.Adj x y) ((output g c).dec x y) 1 0 := by
  have hv := Emitter.adjacency_eval c.e c.k x y
  split
  · exact hv.mpr (by assumption)
  · have hvb := Emitter.adjacency_bit c.e c.k x y
    dsimp only at hvb
    rcases hvb with hzero | hone
    · exact hzero
    · exact False.elim (‹¬(output g c).G.Adj x y› (hv.mp hone))

theorem output_class (g : ℕ) (hg : 3 ≤ g) (c : CutInput) :
    (output g c).G.Colorable 3 ∧ (g : ℕ∞) ≤ (output g c).G.egirth := by
  obtain ⟨hc, hgi, _⟩ := Encoding.reduction c.e g hg c.k
  exact ⟨hc, hgi⟩

theorem output_yes (g : ℕ) (hg : 3 ≤ g) (c : CutInput) :
    cutProblem.yes c ↔ (wienerProblem g).yes (output g c) := by
  obtain ⟨hc, hgi, hh, _⟩ := Encoding.reduction c.e g hg c.k
  exact ⟨fun h => ⟨hc, hgi, hh.mpr h⟩, fun h => hh.mp h.2.2⟩

theorem reductionCode_run (g : ℕ) (hg : 3 ≤ g) (c : CutInput) :
    (reductionCode g).run (cutProblem.tape c) = graphTape (output g c) := by
  have hs : 3 ≤ lengthFor g := by unfold lengthFor; omega
  change Tape.matrix (output g c).n (output g c).t
    (fun i j => eval c.m (Emitter.input c.e c.k) (Emitter.registers i.val j.val)
      (Emitter.adjacencyCode (lengthFor g))) =
    Tape.matrix (output g c).n (min (output g c).t ((output g c).n^3))
      (fun i j => @ite ℕ ((output g c).G.Adj i j) ((output g c).dec i j) 1 0)
  have ht : (output g c).t ≤ (output g c).n^3 := target_fits (n:=c.n) hs c.k
  rw [min_eq_left ht]
  congr 1
  funext i j
  exact cell g c i j

theorem reduce_map (g : ℕ) (hg : 3 ≤ g) :
    ∃ (program : Cmd) (p : Budget), ∀ a : CutInput,
      (cutProblem.yes a ↔ (wienerProblem g).yes (output g a)) ∧
      program.run (cutProblem.tape a) = graphTape (output g a) ∧
      program.Within (p.atSize (a.n+a.m)) (cutProblem.tape a) ∧
      (output g a).n ≤ p.atSize (a.n+a.m) := by
  let s := lengthFor g
  let b := reductionBudget s
  obtain ⟨p, hp⟩ := matrix_cost (Emitter.sizeCode s) (Emitter.thresholdCode s)
    (Emitter.adjacencyCode s) b
  refine ⟨reductionCode g, p, fun a => ⟨output_yes g hg a, reductionCode_run g hg a, ?_⟩⟩
  have horder := order_fits a.n a.m s
  have hsum : a.n+a.m+size a.n a.m s+2 ≤ b.atSize (a.n+a.m) := by
    simp only [b, reductionBudget, Budget.atSize]
    omega
  have hn : (cutProblem.tape a).n ≤ b.atSize (a.n+a.m) := by
    change a.m ≤ b.atSize (a.n+a.m)
    omega
  have hf : Fits (cutProblem.tape a).mem (fun _ => 0) (b.atSize (a.n+a.m)) :=
    ⟨fun i j k => ((Emitter.fits_zero a.e a.k s).1 i j k).trans hsum,
      fun _ => Nat.zero_le _⟩
  have hd : (cutProblem.tape a).read (Emitter.sizeCode s) ≤ b.atSize (a.n+a.m) := by
    change size a.n a.m s ≤ b.atSize (a.n+a.m)
    omega
  exact hp (a.n+a.m) (cutProblem.tape a) hn hf hd

theorem reduce (g : ℕ) (hg : 3 ≤ g) : Reduces cutProblem (wienerProblem g) := by
  obtain ⟨code,p,h⟩ := reduce_map g hg
  exact ⟨output g, code, p, h⟩

end WienerOrientations.Word
