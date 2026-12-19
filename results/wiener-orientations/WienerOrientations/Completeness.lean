module

public import WienerOrientations.Membership
public import WienerOrientations.Reduction

@[expose] public section

/-! Corollary 6.2 in the fixed word-program model. Both full recognition
and the promise version use membership and reduction proved here.
Only the last implication invokes the external Simple Max Cut premise. -/
namespace WienerOrientations.Word
set_option autoImplicit false

def allowed (g : ℕ) (x : GraphInput) : Prop :=
  x.G.Colorable 3 ∧ (g : ℕ∞) ≤ x.G.egirth

def restricted (g : ℕ) : Problem where
  Input := {x : GraphInput // allowed g x}
  tape x := graphTape x.val
  size x := x.val.n
  yes x := minimum x.val.G ≤ x.val.t

/-- Guessing and acceptance cannot inspect unencoded proof fields. -/
theorem InNP.tape_invariant {P : Problem} (h : InNP P)
    {x y : P.Input} (e : P.tape x = P.tape y) : P.yes x ↔ P.yes y := by
  obtain ⟨prep,check,test,_,h⟩ := h
  let accept (z : Tape) := ∃ w : Guess (prep.run z).n,
    (check.run ((prep.run z).extend w)).read test = 1
  have hx : P.yes x ↔ accept (P.tape x) := (h x).2.2.2.2
  have hy : P.yes y ↔ accept (P.tape y) := (h y).2.2.2.2
  exact hx.trans ((iff_of_eq (congrArg accept e)).trans hy.symm)

/-- The named-edge input has no information advantage over its tape. -/
theorem cut_invariant {a b : CutInput} (e : cutProblem.tape a = cutProblem.tape b) :
    cutProblem.yes a ↔ cutProblem.yes b := by
  have ee : graphTape (output 3 a) = graphTape (output 3 b) := by
    rw [← reductionCode_run 3 le_rfl a, ← reductionCode_run 3 le_rfl b, e]
  exact (output_yes 3 le_rfl a).trans
    (((member 3).tape_invariant (x := output 3 a) (y := output 3 b) ee).trans
      (output_yes 3 le_rfl b).symm)

theorem restricted_member (g : ℕ) : InNP (restricted g) := by
  obtain ⟨a,b,t,p,h⟩ := member g
  refine ⟨a,b,t,p,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨hp,hz,hw,hc,he⟩ := h x
  have iff : minimum x.G ≤ x.t ↔ (wienerProblem g).yes x :=
    ⟨fun hh => ⟨hx.1,hx.2,hh⟩,fun hh => hh.2.2⟩
  exact ⟨hp,hz,hw,hc, iff.trans he⟩

theorem restricted_reduce (g : ℕ) (hg : 3 ≤ g) :
    Reduces cutProblem (restricted g) := by
  obtain ⟨cmd,p,h⟩ := reduce_map g hg
  let f : CutInput → {x : GraphInput // allowed g x} :=
    fun a => ⟨output g a, output_class g hg a⟩
  refine ⟨f,cmd,p,?_⟩
  intro a
  obtain ⟨he,hout,hc,hs⟩ := h a
  have hx := output_class g hg a
  have iff : (wienerProblem g).yes (output g a) ↔ minimum (output g a).G ≤ (output g a).t :=
    ⟨fun hh => hh.2.2,fun hh => ⟨hx.1,hx.2,hh⟩⟩
  exact ⟨he.trans iff,hout,hc,hs⟩

theorem transfer {S T : Problem} (hn : InNP T) (hr : Reduces S T) (hs : Hard S) :
    Complete T := by
  exact ⟨hn, fun L hl => (hs L hl).trans hr⟩

theorem complete (g : ℕ) (hg : 3 ≤ g) (gjs : Hard cutProblem) :
    Complete (wienerProblem g) := by
  exact transfer (member g) (reduce g hg) gjs

theorem complete_restricted (g : ℕ) (hg : 3 ≤ g) (gjs : Hard cutProblem) :
    Complete (restricted g) := by
  exact transfer (restricted_member g) (restricted_reduce g hg) gjs

end WienerOrientations.Word
