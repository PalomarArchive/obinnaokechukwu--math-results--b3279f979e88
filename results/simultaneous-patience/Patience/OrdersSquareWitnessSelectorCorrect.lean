module
public import Patience.OrdersSquareWitnessSelectorSite

/-! # The existing inner .any returns at its first physical witness -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareWitnessSelector

/-- The physical Boolean is the existing .any result. On success the
candidate stack contains the first source candidate satisfying the test,
not merely an existential witness. -/
def agrees {a : ℕ} (c : Config) (hit : Option (Word a)) : Prop :=
  c.phase=.done ∧ c.out=[hit.isSome] ∧
    ∀ u, hit=some u → candidate c=TernaryIterator.encode u

theorem candidate_loop {a : ℕ} (m x y v : Word a) (vs : List (Word a))
    (hc : (v::vs).IsChain nextWord)
    (hl : ((v::vs).getLast?).map TernaryIterator.encode=some (List.replicate a 2)) :
    ∃ k≤(v::vs).length*selectPrice a,
      agrees (run k (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y) (TernaryIterator.encode v)))
        ((v::vs).find? (squareWitness m x y)) := by
  induction vs generalizing v with
  | nil =>
    cases hs : squareWitness m x y v
    · have hv : TernaryIterator.encode v=List.replicate a 2 := by simpa using hl
      obtain ⟨k,hk,h⟩ := reject_final m x y v hs hv
      refine ⟨k,by simpa using hk,?_⟩
      simp [List.find?,hs,agrees,h.1,h.2]
    · obtain ⟨k,hk,h⟩ := accept_witness m x y v hs
      refine ⟨k,by simpa using hk,?_⟩
      simpa [List.find?,hs,agrees] using h
  | cons q qs ih =>
    cases hs : squareWitness m x y v
    · obtain ⟨hn,ht⟩ := List.isChain_cons_cons.mp hc
      have last' : (q::qs).getLast?.map TernaryIterator.encode=some (List.replicate a 2) := by
        simpa using hl
      obtain ⟨n,hn',en⟩ := reject_advance m x y v q hs hn
      obtain ⟨k,hk,ek⟩ := ih q ht last'
      refine ⟨n+k,?_ ,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · rw [run_add,en]
        simpa [List.find?,hs] using ek
    · obtain ⟨k,hk,h⟩ := accept_witness m x y v hs
      refine ⟨k,hk.trans ?_,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · simpa [List.find?,hs,agrees] using h

/-- The inner squareBit existential selection in the exact source order.
The supplied input consists only of the three fixed canonical words.
The bound is safe when all candidates are rejected, with no padded
execution after a success. It excludes the surrounding y scan. -/
theorem select_inner {a : ℕ} (m x y : Word a) :
    ∃ k≤5*a+2+3^a*selectPrice a,
      let z := run k (start (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y))
      z.phase=.done ∧ z.out=[(words a).any (squareWitness m x y)] ∧
        ∀ u, (words a).find? (squareWitness m x y)=some u → candidate z=TernaryIterator.encode u := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  let yw := TernaryIterator.encode y
  have hy : yw.length=a := TernaryIterator.encode_length y
  have hf := TernaryIterator.encoded_first a
  have hl := TernaryIterator.encoded_last a
  have hc := TernaryIterator.words_ready a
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
    obtain ⟨r,hr,er⟩ := candidate_loop m x y v vs (e ▸ hc) hz
    have len : (v::vs).length=3^a := e ▸ words_length a
    have e₁ : run (5*a+2) (start mw xw yw)=testReady mw xw yw (TernaryIterator.encode v) := by
      simpa only [hy,hv] using seed_input mw xw yw
    refine ⟨5*a+2+r,by rw [len] at hr; omega,?_⟩
    change let z := run (5*a+2+r) (start mw xw yw); _
    rw [run_add (5*a+2) r,e₁]
    have ev := List.isSome_find? (xs:=v::vs) (f:=squareWitness m x y)
    exact ⟨er.1,by simpa only [ev] using er.2.1,er.2.2⟩

end Patience.Orders.FieldSearch.SquareWitnessSelector
