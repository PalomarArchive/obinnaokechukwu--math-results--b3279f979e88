module
public import Patience.OrdersChosenOrderSeedsTM2
public import Patience.OrdersRecipeUnaryValueTM2

/-! # Real ordered word and numeric length from the input-stage bank transfer
The computed unary input length and first actual zero seed are consumed by
the source unary encoder. Other physical source banks stay framed. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderLengthTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev Pref := ChosenOrderSeedsTM2.Bank
abbrev Extra := CapIncrementTM2.Bank
abbrev Bank := Pref ⊕ Extra

abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderSeedsTM2.Alphabet k
  | .inr _ => Bool

inductive Phase
  | pref (p : ChosenOrderSeedsTM2.Phase)
  | enter
  | num (p : RecipeUnaryValueTM2.Phase)
  | done (side : Bool)

abbrev Register := ChosenOrderSeedsTM2.Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

instance : Inhabited Phase := ⟨.pref (.pref .seed)⟩

def prefLayout : Layout ChosenOrderSeedsTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def slot : RecipeUnaryValueTM2.Bank → Bank
  | .todo => .inl (.inl .count)
  | .cap .source => .inl (.inr .zero0)
  | .cap k => .inr k

theorem slot_injective : Function.Injective slot := by
  intro a b h
  cases a with
  | todo => cases b with
    | todo => rfl
    | cap k => cases k <;> simp_all [slot]
  | cap i => cases b with
    | todo => cases i <;> simp_all [slot]
    | cap j => cases i <;> cases j <;> simp_all [slot]

def numberLayout : Layout RecipeUnaryValueTM2.Alphabet Alphabet :=
  ⟨⟨slot,slot_injective⟩,fun k => match k with
    | .todo => Equiv.refl Unit
    | .cap j => match j with
      | .source | .litSave | .litRev | .literal | .saveL | .saveR | .reverse | .packet | .acc | .out =>
        Equiv.refl Bool⟩

def machine (A : ℕ) : Phase → Stmt
  | .pref p => relocate prefLayout Phase.pref (fun _ => .enter) (ChosenOrderSeedsTM2.machine A p)
  | .enter => .load (fun _ => none) (.goto (fun _ => .num (.ready false)))
  | .num p => relocate numberLayout Phase.num (fun r => .done (r.getD false))
      (RecipeUnaryValueTM2.machine p)
  | .done _ => .halt

def input (bs : List Bool) : Cfg := TM2.init (.inl (.inl .original)) bs

theorem prefView (s : Stacks) (k : Pref) : project prefLayout s k=s (.inl k) := by
  change (s (.inl k)).map id=s (.inl k)
  rw [List.map_id_fun];rfl

private theorem numberTodo (s : Stacks) :
    project numberLayout s .todo=s (.inl (.inl .count)) := by
  change (s (.inl (.inl .count))).map id=_
  rw [List.map_id_fun];rfl

private theorem number_source (s : Stacks) :
    project numberLayout s (.cap .source)=s (slot (.cap .source)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_litSave (s : Stacks) :
    project numberLayout s (.cap .litSave)=s (slot (.cap .litSave)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_litRev (s : Stacks) :
    project numberLayout s (.cap .litRev)=s (slot (.cap .litRev)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_literal (s : Stacks) :
    project numberLayout s (.cap .literal)=s (slot (.cap .literal)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_saveL (s : Stacks) :
    project numberLayout s (.cap .saveL)=s (slot (.cap .saveL)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_saveR (s : Stacks) :
    project numberLayout s (.cap .saveR)=s (slot (.cap .saveR)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_reverse (s : Stacks) :
    project numberLayout s (.cap .reverse)=s (slot (.cap .reverse)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_packet (s : Stacks) :
    project numberLayout s (.cap .packet)=s (slot (.cap .packet)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_acc (s : Stacks) :
    project numberLayout s (.cap .acc)=s (slot (.cap .acc)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

private theorem number_out (s : Stacks) :
    project numberLayout s (.cap .out)=s (slot (.cap .out)) := by
  change List.map id _ = _
  rw [List.map_id_fun];rfl

theorem encoded_prefix {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    let W := ell*(A+1)+5
    let side := RecipeUnaryValueTM2.flipAfter ell false
    ∃ k≤ChosenOrderSeedsTM2.prefixTicks A w+ell*(28*W+17)+4, ∃ s' : Stacks,
      Ticks (TM2.step (machine A)) k (input s) ⟨none,some side,s'⟩ ∧
      project numberLayout s'=RecipeUnaryValueTM2.owned side [] (bits W ell) [] [] ∧
      (∀ j : Pref, (∀ b, Sum.inl j≠slot b) →
        s' (.inl j)=ChosenOrderSeedsTM2.owned s (bits ell R) ell (A+1) W j) := by
  intro s ell W side
  obtain ⟨n,hn,u,hN⟩ := ChosenOrderSeedsTM2.encoded_prefix (A := A) hR
  have hnp : n≤ChosenOrderSeedsTM2.prefixTicks A w := hn.trans (by
    have he : inputLength R≤w+1 := by
      by_cases hz : R=0
      · subst R
        exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
    unfold ChosenOrderSeedsTM2.prefixTicks ChosenOrderPrefixTM2.prefixTicks RecipeWorkspaceTapeMachine.price
    have h5 : (A+1)*(5*inputLength R+6)≤(A+1)*(5*(w+1)+6) := Nat.mul_le_mul_left _ (by omega)
    have h7 : inputLength R*(A+1)≤(w+1)*(A+1) := Nat.mul_le_mul_right _ he
    omega)
  have hp : Related prefLayout Phase.pref (fun _ => .enter)
      (ChosenOrderSeedsTM2.input s) (input s) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [prefView]
    cases j with
    | inl j => cases j <;> rfl
    | inr j => cases j <;> rfl
  obtain ⟨st,hS,hP,hF⟩ := halt_to_next prefLayout Phase.pref (fun _ => .enter)
    (ChosenOrderSeedsTM2.machine A) (machine A) (fun _ => rfl) hN hp
  let c : Cfg := ⟨some (.num (.ready false)),none,st⟩
  have he : Ticks (TM2.step (machine A)) 1 ⟨some .enter,u,st⟩ c := ticks_one rfl
  have hc : Related numberLayout Phase.num (fun r => .done (r.getD false))
      (RecipeUnaryValueTM2.ready false (List.replicate ell ()) (bits W 0)) c := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j with
    | todo =>
      rw [numberTodo]
      have e := congrFun hP (.inl .count)
      rw [prefView] at e
      exact e
    | cap j =>
      cases j with
      | source =>
        rw [number_source]
        have e := congrFun hP (.inr .zero0)
        rw [prefView] at e
        change st (.inl (.inr .zero0))=bits W 0
        have hz : bits W 0=List.replicate W false := by
          induction W with
          | zero => rfl
          | succ k ih => exact congrArg (false::·) ih
        rw [hz]
        exact e
      | _ =>
        first | rw [number_litSave] | rw [number_litRev] | rw [number_literal] | rw [number_saveL] | rw [number_saveR] | rw [number_reverse] | rw [number_packet] | rw [number_acc] | rw [number_out]
        apply hF
        intro k hbad
        cases hbad
  have hfit : 0+ell<2^W := by
    simpa only [Nat.zero_add,W,initWidth] using (RecipeLevelsMachine.work_width_fits A ell).2.1
  obtain ⟨m,hm,hM⟩ := RecipeUnaryValueTM2.encoded_unary hfit false
  simp only [Nat.zero_add] at hM
  obtain ⟨z,hZ,hZp,hZf⟩ := halt_to_next numberLayout Phase.num
    (fun r => .done (r.getD false)) RecipeUnaryValueTM2.machine (machine A) (fun _ => rfl) hM hc
  have hstop : Ticks (TM2.step (machine A)) 1 ⟨some (.done side),some side,z⟩
      ⟨none,some side,z⟩ := ticks_one rfl
  refine ⟨n+1+m+1,by omega,z,ticks_join (ticks_join (ticks_join hS he) hZ) hstop,hZp,?_⟩
  intro j hJ
  exact (hZf _ hJ).trans (by
    have e := congrFun hP j
    rw [prefView] at e
    exact e)

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
open CountedStackCompiler (stackCalls Bounded)

def phaseCode : Phase → Fin 4 × (Option ChosenOrderSeedsTM2.Phase × Option RecipeUnaryValueTM2.Phase × Bool)
  | .pref p => (0,some p,none,false)
  | .enter => (1,none,none,false)
  | .num p => (2,none,some p,false)
  | .done b => (3,none,none,b)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => ChosenOrderSeedsTM2.bankSymbols k
  | .inr _ => inferInstanceAs (Fintype Bool)

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S := by
  have h : TM2.Supports (machine A) Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports (machine A) h⟩

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | pref p => rw [machine,relocate_calls]; exact ChosenOrderSeedsTM2.stack_calls A p
  | num p =>
    rw [machine,relocate_calls]
    exact (RecipeUnaryValueTM2.stack_calls p).trans ((by decide : 1≤2).trans (le_max_right ..))
  | enter | done => exact Nat.zero_le _

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit (.inl (.inl .original)) bs)

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) (.inl (.inl .original)) bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k with
  | inl k =>
    cases k with
    | inl k => cases k <;> first | exact le_rfl | exact Nat.zero_le _
    | inr k => cases k <;> exact Nat.zero_le _
  | inr k => exact Nat.zero_le _

def prefixTicks (A w : ℕ) :=
  ChosenOrderSeedsTM2.prefixTicks A w+(w+1)*(28*((w+1)*(A+1)+5)+17)+4

def tapePolynomial (A w : ℕ) :=
  let T := prefixTicks A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem encoded_prefix_one_tape {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    let W := ell*(A+1)+5
    let side := RecipeUnaryValueTM2.flipAfter ell false
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial A w, ∃ s' : Stacks,
      TrCfg ⟨none,some side,s'⟩ z ∧
      Ticks (TM1.step (tr (machine A))) t (tapeInput s) z ∧
      project numberLayout s'=RecipeUnaryValueTM2.owned side [] (bits W ell) [] [] ∧
      (∀ j : Pref, (∀ b, Sum.inl j≠slot b) →
        s' (.inl j)=ChosenOrderSeedsTM2.owned s (bits ell R) ell (A+1) W j) := by
  intro s ell W side
  obtain ⟨n,hn,st,hN,hP,hF⟩ := encoded_prefix (A := A) hR
  have hlen : ell≤w+1 := by
    by_cases hz : R=0
    · subst R
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  have hn' : n≤prefixTicks A w := hn.trans (by
    change ChosenOrderSeedsTM2.prefixTicks A w+ell*(28*W+17)+4≤_
    unfold prefixTicks W
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hlen
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)) _)) _) _)
  have hb : Bounded (input s).stk w := by simpa only [s,bits_length] using input_bound s
  let B := max (A+1) 2
  obtain ⟨z,t,ht,hZ,hT⟩ := CountedStackCompiler.translate_run (machine A) hN
    (input_related s) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B hn'
  have ho : 2*(w+n*B)+3≤2*(w+prefixTicks A w*B)+3 := by omega
  change ∃ z, ∃ t≤prefixTicks A w*(1+B*(2*(w+prefixTicks A w*B)+3)), ∃ s', _
  exact ⟨z,t,ht.trans (Nat.mul_le_mul hn' (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),
    st,hZ,hT,hP,hF⟩

end Patience.Orders.Query.ChosenOrderLengthTM2
