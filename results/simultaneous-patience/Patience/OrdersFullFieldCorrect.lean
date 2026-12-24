module
public import Patience.OrdersFullFieldPresent

/-! # Exact field sign Boolean with literal fullField branching -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldMachine

def modulusBound (a : ℕ) : ℕ := 2*a+1+3^a*CountedModulusMachine.selectPrice a

def fieldPrice (a : ℕ) : ℕ := modulusBound a+squareBound a+19*a+12

theorem modulus_none_step (c : Config) (hp : c.phase=.modulus)
    (hd : c.mdl.phase=.done) (hn : CountedModulusMachine.result c.mdl=none) :
    step c={c with phase := .emit true} := by
  cases hh : c.mdl.out with
  | nil => simp [step,hp,hd,hh]
  | cons b bs =>
    cases b with
    | false => simp [step,hp,hd,hh]
    | true => simp [CountedModulusMachine.result,hh] at hn

theorem modulus_missing_step (c : Config) (hp : c.phase=.modulus)
    (hd : c.mdl.phase=.done) (hn : (c.presentLeft && c.presentRight)=false) :
    step c={c with phase := .emit true} := by
  cases hh : c.mdl.out with
  | nil => simp [step,hp,hd,hh]
  | cons b bs => cases b <;> simp [step,hp,hd,hh,hn]

theorem modulus_present_step (c : Config) (hp : c.phase=.modulus)
    (hd : c.mdl.phase=.done) (ht : (c.presentLeft && c.presentRight)=true)
    {ms : List K} (he : CountedModulusMachine.result c.mdl=some ms) :
    step c={c with phase := .same} ∧ CountedModulusMachine.candidate c.mdl=ms := by
  cases hh : c.mdl.out with
  | nil => simp [CountedModulusMachine.result,hh] at he
  | cons b bs =>
    cases b with
    | false => simp [CountedModulusMachine.result,hh] at he
    | true =>
      refine ⟨by simp [step,hp,hd,hh,ht],?_⟩
      simpa [CountedModulusMachine.result,hh] using he

theorem routed_true (c : Config) (ho : c.out=[]) (e : step c={c with phase := .emit true}) :
    answered (run 2 c) true c.dif.left c.dif.right := by
  change answered (run 1 (step c)) _ _ _
  rw [e]
  simp [answered,run,step,ho]

theorem after_modulus {a : ℕ} (x y : Option (Word a)) (mdl : CountedModulusMachine.Config)
    (hd : mdl.phase=.done)
    (hr : CountedModulusMachine.result mdl=(Gates.countedModulus a).1.map TernaryIterator.encode) :
    ∃ k≤squareBound a+19*a+12,
      let xs := x.map TernaryIterator.encode
      let ys := y.map TernaryIterator.encode
      let c := {start (List.replicate a ()) xs ys with mdl := mdl}
      answered (run k c) (Gates.fullField a x y).1 (xs.getD []) (ys.getD []) := by
  cases hmod : (Gates.countedModulus a).1 with
  | none =>
    let c := {start (List.replicate a ()) (x.map TernaryIterator.encode) (y.map TernaryIterator.encode) with mdl := mdl}
    have hr' : CountedModulusMachine.result c.mdl=none := by
      simpa only [hmod,Option.map_none] using hr
    have hs := modulus_none_step c rfl hd hr'
    refine ⟨2,by omega,?_⟩
    change answered (run 2 c) _ c.dif.left c.dif.right
    simpa only [Gates.fullField,hmod] using routed_true c rfl hs
  | some m =>
    cases x with
    | none =>
      let c := {start (List.replicate a ()) none (y.map TernaryIterator.encode) with mdl := mdl}
      have hs := modulus_missing_step c rfl hd rfl
      refine ⟨2,by omega,?_⟩
      change answered (run 2 c) _ c.dif.left c.dif.right
      simpa only [Gates.fullField,hmod] using routed_true c rfl hs
    | some u =>
      cases y with
      | none =>
        let c := {start (List.replicate a ()) (some (TernaryIterator.encode u)) none with mdl := mdl}
        have hs : step c={c with phase := .emit true} :=
          modulus_missing_step c rfl hd (by rfl)
        refine ⟨2,by omega,?_⟩
        change answered (run 2 c) _ c.dif.left c.dif.right
        simpa only [Gates.fullField,hmod] using routed_true c rfl hs
      | some v =>
        let xs := TernaryIterator.encode u
        let ys := TernaryIterator.encode v
        let c := {start (List.replicate a ()) (some xs) (some ys) with mdl := mdl}
        have hr' : CountedModulusMachine.result c.mdl=some (TernaryIterator.encode m) := by
          simpa only [hmod,Option.map_some] using hr
        have ⟨hs,hc⟩ := modulus_present_step c rfl hd rfl hr'
        obtain ⟨k,hk,he⟩ := present_answer m u v mdl hc
        refine ⟨1+k,by omega,?_⟩
        change answered (run (1+k) c) _ xs ys
        have e₁ : run 1 c=step c := rfl
        rw [run_add 1 k,e₁,hs]
        simp only [Gates.fullField,hmod]
        cases hb : (Gates.same u v).1 <;> simpa [hb] using he

/-- The literal field query Boolean from one unary degree input and
option-tagged canonical trit operands. All physical branches, including
preserved original operands, match the source result. No numeric gate
subtotal or binary-order-address conversion is claimed. -/
theorem fullField_input (a : ℕ) (x y : Option (Word a)) :
    ∃ k≤fieldPrice a,
      let xs := x.map TernaryIterator.encode
      let ys := y.map TernaryIterator.encode
      answered (run k (start (List.replicate a ()) xs ys))
        (Gates.fullField a x y).1 (xs.getD []) (ys.getD []) := by
  let xs := x.map TernaryIterator.encode
  let ys := y.map TernaryIterator.encode
  let c := start (List.replicate a ()) xs ys
  obtain ⟨n,hn,hd,_,hr⟩ := CountedModulusMachine.countedModulus_input a
  let mdl := CountedModulusMachine.run n (CountedModulusMachine.start (List.replicate a ()))
  obtain ⟨j,hj,ej⟩ := run_modulus n c mdl rfl rfl
  obtain ⟨k,hk,ek⟩ := after_modulus x y mdl hd hr
  refine ⟨j+k,by unfold fieldPrice modulusBound; omega,?_⟩
  change answered (run (j+k) c) _ _ _
  rw [run_add j k,ej]
  exact ek

theorem computedBit_input (a : ℕ) (x y : Option (Word a)) :
    ∃ k≤fieldPrice a,
      let xs := x.map TernaryIterator.encode
      let ys := y.map TernaryIterator.encode
      answered (run k (start (List.replicate a ()) xs ys))
        (computedBit a x y) (xs.getD []) (ys.getD []) := by
  simpa only [(Gates.fullField_spec a x y).1] using fullField_input a x y

open Patience.Orders.Query in
/-- Literal Paley query at the existing mathematical decodeWord
addresses. These coefficient words are assumed already physically
present; this theorem does not execute binary address decoding. -/
theorem paleyBit_input (j : ℕ) (i k : Fin (3^(2*j+1)+1)) :
    ∃ n≤fieldPrice (2*j+1),
      let a := 2*j+1
      let xs := (decodeWord a i).map TernaryIterator.encode
      let ys := (decodeWord a k).map TernaryIterator.encode
      answered (run n (start (List.replicate a ()) xs ys))
        (paleyBit j i k) (xs.getD []) (ys.getD []) :=
  computedBit_input (2*j+1) (decodeWord (2*j+1) i) (decodeWord (2*j+1) k)

end Patience.Orders.FieldSearch.FullFieldMachine
