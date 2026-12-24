module
public import Patience.OrdersCountedModulusSite

/-! # Actual source modulus first selection and physical optional result -/
@[expose] public section
namespace Patience.Orders.FieldSearch.CountedModulusMachine

def agrees {a : ℕ} (c : Config) (hit : Option (Word a)) : Prop :=
  c.phase=.done ∧ c.out=[hit.isSome] ∧
    ∀ u, hit=some u → candidate c=TernaryIterator.encode u

theorem candidate_loop {a : ℕ} (v : Word a) (vs : List (Word a))
    (hc : (v::vs).IsChain nextWord)
    (hl : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate a 2)) :
    ∃ k≤(v::vs).length*selectPrice a,
      agrees (run k (testReady (TernaryIterator.encode v)))
        ((v::vs).find? (fun w => (Gates.testRun w).1)) := by
  induction vs generalizing v with
  | nil =>
    cases hs : (Gates.testRun v).1
    · have hv : TernaryIterator.encode v=List.replicate a 2 := by simpa using hl
      obtain ⟨k,hk,h⟩ := reject_final v hs hv
      refine ⟨k,by simpa using hk,?_⟩
      simp [List.find?,hs,agrees,h.1,h.2]
    · obtain ⟨k,hk,h⟩ := accept_candidate v hs
      refine ⟨k,by simpa using hk,?_⟩
      simpa [List.find?,hs,agrees] using h
  | cons q qs ih =>
    cases hs : (Gates.testRun v).1
    · obtain ⟨hn,ht⟩ := List.isChain_cons_cons.mp hc
      have last' : (q::qs).getLast?.map TernaryIterator.encode=some (List.replicate a 2) := by
        simpa using hl
      obtain ⟨n,hn',en⟩ := reject_advance v q hs hn
      obtain ⟨k,hk,ek⟩ := ih q ht last'
      refine ⟨n+k,?_ ,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · rw [run_add,en]
        simpa [List.find?,hs] using ek
    · obtain ⟨k,hk,h⟩ := accept_candidate v hs
      refine ⟨k,hk.trans ?_,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · simpa [List.find?,hs,agrees] using h

/-- Interpret the emitted success bit and the already-stored candidate
as the optional result. No new stack is constructed by the controller. -/
def result (c : Config) : Option (List K) :=
  c.out.head?.bind (fun b => if b then some (candidate c) else none)

theorem result_agrees {a : ℕ} (c : Config) (u : Option (Word a)) (h : agrees c u) :
    result c=u.map TernaryIterator.encode := by
  rcases h with ⟨_,hb,hv⟩
  cases u with
  | none => simp [result,hb]
  | some v => simp [result,hb,hv v rfl]

theorem countedModulus_first (a : ℕ) :
    (Gates.countedModulus a).1=(words a).find? (fun w => (Gates.testRun w).1) := by
  unfold Gates.countedModulus
  exact (Gates.first_spec Gates.testRun (words a) _ (fun x _ => (Gates.testRun_spec x).2)).1

theorem degree_empty_step (c : Config) (h : c.degree=[]) :
    (step c).degree=[] := by
  cases hp : c.phase with
  | seed => simp [step,hp,h]
  | test =>
    by_cases q : c.scan.phase=.done
    · cases hq : c.scan.out <;> simp [step,hp,q,hq,h]
    · simp [step,hp,q,h]
  | clear => cases hq : c.scan.index.source <;> simp [step,hp,hq,h]
  | advance =>
    cases hq : c.iter <;> simp [step,hp,hq,h,iterWrite,setCandidate]
    case ready b => cases b <;> rfl
  | pushZero => simp [step,hp,h,setCandidate]
  | emit b => simp [step,hp,h]
  | done => simp [step,hp,h]
  | invalid => simp [step,hp,h]

theorem degree_empty_run (n : ℕ) (c : Config) (h : c.degree=[]) : (run n c).degree=[] := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih _ (degree_empty_step c h)

/-- The exact first projection of the source counted modulus selector.
The input is a physical unary degree stack. All coefficient generation,
nested tests, cleanup, and canonical successor moves are counted.
A success leaves the exact source modulus in its physical trit bank. -/
theorem countedModulus_input (a : ℕ) :
    ∃ k≤2*a+1+3^a*selectPrice a,
      let z := run k (start (List.replicate a ()))
      z.phase=.done ∧ z.degree=[] ∧ result z=(Gates.countedModulus a).1.map TernaryIterator.encode := by
  have hf := TernaryIterator.encoded_first a
  have hl := TernaryIterator.encoded_last a
  have hc := TernaryIterator.words_ready a
  rw [countedModulus_first]
  cases e : words a with
  | nil =>
    have hh := words_length a
    rw [e,List.length_nil] at hh
    have p : 0<3^a := by positivity
    omega
  | cons v vs =>
    have hv : TernaryIterator.encode v=List.replicate a 0 := by
      simpa [TernaryIterator.encodedWords,e] using hf
    have hz : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate a 2) := by
      rw [←List.getLast?_map,←e]
      exact hl
    obtain ⟨r,hr,er⟩ := candidate_loop v vs (e ▸ hc) hz
    have len : (v::vs).length=3^a := e ▸ words_length a
    have hs : run (2*a+1) (start (List.replicate a ()))=testReady (TernaryIterator.encode v) := by
      rw [hv]
      exact seed_input a
    refine ⟨2*a+1+r,by rw [len] at hr; omega,?_⟩
    change let z := run (2*a+1+r) (start (List.replicate a ())); _
    rw [run_add (2*a+1) r,hs]
    exact ⟨er.1,degree_empty_run _ _ rfl,result_agrees _ _ er⟩

/-- The same exact physical selection implements the source findModulus
output representation. This is a functional corollary, not execution of
FieldProgram's separate per-candidate short-circuit predicate. -/
theorem findModulus_input (a : ℕ) :
    ∃ k≤2*a+1+3^a*selectPrice a,
      let z := run k (start (List.replicate a ()))
      z.phase=.done ∧ result z=(findModulus a).map TernaryIterator.encode := by
  obtain ⟨k,hk,h⟩ := countedModulus_input a
  refine ⟨k,hk,h.1,?_⟩
  rw [←(Gates.countedModulus_spec a).1]
  exact h.2.2

theorem irreducible_input {a : ℕ} (ha : 0<a) :
    ∃ w : Word a, Irreducible (poly w).val ∧
      ∃ k≤2*a+1+3^a*selectPrice a,
        let z := run k (start (List.replicate a ()))
        z.phase=.done ∧ result z=some (TernaryIterator.encode w) := by
  obtain ⟨w,hw,hirr⟩ := findModulus_spec ha
  obtain ⟨k,hk,h⟩ := findModulus_input a
  refine ⟨w,hirr,k,hk,h.1,?_⟩
  simpa only [hw,Option.map_some] using h.2

end Patience.Orders.FieldSearch.CountedModulusMachine
