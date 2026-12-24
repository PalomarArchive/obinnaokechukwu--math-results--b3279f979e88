module
public import Patience.OrdersSquareOuterSite

/-! # End-to-end short-circuit squareBit, with physical first witness -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareOuterMachine

open SquareWitnessSelector (nextWord)

def agrees {a : ℕ} (m x : Word a) (c : Config) (hit : Option (Word a)) : Prop :=
  c.phase=.done ∧ c.out=[hit.isSome] ∧
    ∀ y, hit=some y → candidate c=TernaryIterator.encode y ∧
      ∀ v, firstInner m x y=some v → witness c=TernaryIterator.encode v

theorem candidate_loop {a : ℕ} (m x y : Word a) (ys : List (Word a))
    (hc : (y::ys).IsChain nextWord)
    (hl : ((y::ys).getLast?).map TernaryIterator.encode=some (List.replicate a 2)) :
    ∃ k≤(y::ys).length*outerPrice a,
      agrees m x (run k (testReady (TernaryIterator.encode m) (TernaryIterator.encode x)
        (TernaryIterator.encode y))) ((y::ys).find? (accepted m x)) := by
  induction ys generalizing y with
  | nil =>
    cases hs : firstInner m x y with
    | none =>
      have hb : accepted m x y=false := by rw [accepted_eq,hs]; rfl
      have hv : TernaryIterator.encode y=List.replicate a 2 := by simpa using hl
      obtain ⟨k,hk,h⟩ := reject_final m x y hs hv
      refine ⟨k,by simpa using hk,?_⟩
      simp [List.find?,hb,agrees,h.1,h.2]
    | some v =>
      have hb : accepted m x y=true := by rw [accepted_eq,hs]; rfl
      obtain ⟨k,hk,h⟩ := accept_candidate m x y v hs
      refine ⟨k,by simpa using hk,?_⟩
      simp only [List.find?,hb,agrees,Option.isSome_some]
      exact ⟨h.1,h.2.1,fun z hz => by cases hz; exact ⟨h.2.2.1,fun v' hv' => by
        rw [hs] at hv'; cases hv'; exact h.2.2.2⟩⟩
  | cons q qs ih =>
    cases hs : firstInner m x y with
    | none =>
      have hb : accepted m x y=false := by rw [accepted_eq,hs]; rfl
      obtain ⟨hn,ht⟩ := List.isChain_cons_cons.mp hc
      have last' : (q::qs).getLast?.map TernaryIterator.encode=some (List.replicate a 2) := by
        simpa using hl
      obtain ⟨n,hn',en⟩ := reject_advance m x y q hs hn
      obtain ⟨k,hk,ek⟩ := ih q ht last'
      refine ⟨n+k,?_ ,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · rw [run_add,en]
        simpa [List.find?,hb] using ek
    | some v =>
      have hb : accepted m x y=true := by rw [accepted_eq,hs]; rfl
      obtain ⟨k,hk,h⟩ := accept_candidate m x y v hs
      refine ⟨k,hk.trans ?_,?_⟩
      · rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      · simp only [List.find?,hb,agrees,Option.isSome_some]
        exact ⟨h.1,h.2.1,fun z hz => by cases hz; exact ⟨h.2.2.1,fun v' hv' => by
          rw [hs] at hv'; cases hv'; exact h.2.2.2⟩⟩

/-- The actual short-circuit source squareBit path from stored m and x.
Success returns the exact first y and first v on their existing physical
stacks. This bound includes zero construction, cleanup and all attempted
inner selectors, not just the arithmetic or Boolean gates. -/
theorem squareBit_input {a : ℕ} (m x : Word a) :
    ∃ k≤5*a+2+3^a*outerPrice a,
      let z := run k (start (TernaryIterator.encode m) (TernaryIterator.encode x))
      z.phase=.done ∧ z.out=[squareBit m x] ∧
        ∀ y, (words a).find? (accepted m x)=some y → candidate z=TernaryIterator.encode y ∧
          ∀ v, firstInner m x y=some v → witness z=TernaryIterator.encode v := by
  let mw := TernaryIterator.encode m
  let xw := TernaryIterator.encode x
  have hm : mw.length=a := TernaryIterator.encode_length m
  have hf := TernaryIterator.encoded_first a
  have hl := TernaryIterator.encoded_last a
  have hc := TernaryIterator.words_ready a
  have hb : squareBit m x=(words a).any (accepted m x) := rfl
  rw [hb]
  cases e : words a with
  | nil =>
    have hh := words_length a
    rw [e,List.length_nil] at hh
    have p : 0<3^a := by positivity
    omega
  | cons y ys =>
    have hy : TernaryIterator.encode y=List.replicate a 0 := by
      simpa [TernaryIterator.encodedWords,e] using hf
    have hz : ((y::ys).getLast?).map TernaryIterator.encode=some (List.replicate a 2) := by
      rw [←List.getLast?_map,←e]
      exact hl
    obtain ⟨r,hr,er⟩ := candidate_loop m x y ys (e ▸ hc) hz
    have len : (y::ys).length=3^a := e ▸ words_length a
    have e₁ : run (5*a+2) (start mw xw)=testReady mw xw (TernaryIterator.encode y) := by
      simpa only [hm,hy] using seed_input mw xw
    refine ⟨5*a+2+r,by rw [len] at hr; omega,?_⟩
    change let z := run (5*a+2+r) (start mw xw); _
    rw [run_add (5*a+2) r,e₁]
    have ev := List.isSome_find? (xs:=y::ys) (f:=accepted m x)
    exact ⟨er.1,by simpa only [ev] using er.2.1,er.2.2⟩

theorem squareRun_bit_input {a : ℕ} (m x : Word a) :
    ∃ k≤5*a+2+3^a*outerPrice a,
      let z := run k (start (TernaryIterator.encode m) (TernaryIterator.encode x))
      z.phase=.done ∧ z.out=[(Gates.squareRun m x).1] := by
  obtain ⟨k,hk,h⟩ := squareBit_input m x
  rw [(Gates.squareRun_spec m x).1]
  exact ⟨k,hk,h.1,h.2.1⟩

end Patience.Orders.FieldSearch.SquareOuterMachine
