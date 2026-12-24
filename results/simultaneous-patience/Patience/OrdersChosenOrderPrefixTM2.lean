module
public import Patience.OrdersRecipeWorkspaceTM2
public import Patience.OrdersStackLinker

/-! # First two chosen-order stages as one actual stack program
Physically seed the fixed A+1 unary exponent, run the original
binary scan, then reuse its unary result bank as the original
workspace width scan's input. The normalized cap and original raw
input are frozen banks across that second scan, not copied or reset. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderPrefixTM2
open Turing Function Patience.Orders.Binary
open StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls Bounded)

inductive Bank
  | original | saved | reversed | count | output | rounds | saveEll | saveRounds | width
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .original | .saved | .reversed | .output => Bool
  | _ => Unit

inductive Phase
  | seed | read (p : RecipeLengthTM2.Phase) | work (p : RecipeWorkspaceTM2.Phase) | done

instance : Finite Phase := by
  let f : Phase → Unit ⊕ (RecipeLengthTM2.Phase ⊕ (RecipeWorkspaceTM2.Phase ⊕ Unit))
    | .seed => .inl ()
    | .read q => .inr (.inl q)
    | .work q => .inr (.inr (.inl q))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance phaseInitial : Inhabited Phase := ⟨.seed⟩
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .original | .saved | .reversed | .output => (inferInstance : Fintype Bool)
  | .count | .rounds | .saveEll | .saveRounds | .width => (inferInstance : Fintype Unit)

abbrev Register := RecipeLengthTM2.Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def lengthSlot : RecipeLengthTM2.Bank → Bank
  | .original => .original | .saved => .saved | .reversed => .reversed
  | .count => .count | .output => .output

def workSlot : RecipeWorkspaceTM2.Bank → Bank
  | .ell => .count | .rounds => .rounds | .saveEll => .saveEll
  | .saveRounds => .saveRounds | .width => .width

def lengthLayout : Layout RecipeLengthTM2.Alphabet Alphabet :=
  ⟨⟨lengthSlot,by intro a b h; cases a <;> cases b <;> simp_all [lengthSlot]⟩,
    fun k => match k with
      | .original | .saved | .reversed | .output => Equiv.refl Bool
      | .count => Equiv.refl Unit⟩

def workLayout : Layout RecipeWorkspaceTM2.Alphabet Alphabet :=
  ⟨⟨workSlot,by intro a b h; cases a <;> cases b <;> simp_all [workSlot]⟩,
    fun k => match k with
      | .ell | .rounds | .saveEll | .saveRounds | .width => Equiv.refl Unit⟩

def seed : ℕ → Stmt
  | 0 => .goto (fun _ => .read ⟨.wire,.read⟩)
  | n+1 => .push .rounds (fun _ => ()) (seed n)

def machine (A : ℕ) : Phase → Stmt
  | .seed => seed (A+1)
  | .read p => relocate lengthLayout Phase.read (fun _ => .work .outer) (RecipeLengthTM2.machine p)
  | .work p => relocate workLayout Phase.work (fun _ => .done) (RecipeWorkspaceTM2.machine p)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init Bank.original bs

def owned (raw normalized : List Bool) (ell n width : ℕ) : Stacks
  | .original => raw
  | .output => normalized
  | .count => List.replicate ell ()
  | .rounds => List.replicate n ()
  | .width => List.replicate width ()
  | .saved | .reversed | .saveEll | .saveRounds => []

theorem seed_sem (n : ℕ) (s : Stacks) (v : Register) :
    TM2.stepAux (seed n) v s=⟨some (.read ⟨.wire,.read⟩),v,
      update s Bank.rounds (List.append (α := Unit) (List.replicate n ()) (s .rounds))⟩ := by
  induction n generalizing s with
  | zero =>
    change (⟨some (.read ⟨.wire,.read⟩),v,s⟩ : Cfg)=
      ⟨some (.read ⟨.wire,.read⟩),v,update s Bank.rounds (s Bank.rounds)⟩
    rw [Function.update_eq_self]
  | succ n ih =>
    simp only [seed,TM2.stepAux,ih,Function.update_self]
    let tail : List Unit := s Bank.rounds
    have hx : List.append (List.replicate n ()) (()::tail)=
        List.append (List.replicate (n+1) ()) tail := by
      change List.replicate n ()++()::tail=List.replicate (n+1) ()++tail
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    have hh : update (update s Bank.rounds (()::tail)) Bank.rounds
        (List.append (List.replicate n ()) (()::tail))=
        update s Bank.rounds (List.append (List.replicate (n+1) ()) tail) := by
      rw [hx]
      exact Function.update_idem _ _ _
    rw [hh]

theorem seed_input (A : ℕ) (bs : List Bool) :
    TM2.step (machine A) (input bs)=some ⟨some (.read ⟨.wire,.read⟩),none,owned bs [] 0 (A+1) 0⟩ := by
  have he : (input bs).stk=owned bs [] 0 0 0 := by
    funext k
    cases k <;> rfl
  change some (TM2.stepAux (seed (A+1)) none (input bs).stk)=_
  rw [seed_sem,he]
  have hS : update (owned bs [] 0 0 0) Bank.rounds
      (List.append (List.replicate (A+1) ()) (owned bs [] 0 0 0 Bank.rounds))=
      owned bs [] 0 (A+1) 0 := by
    funext k
    cases k <;> first | rfl | simp [owned]
  rw [hS]

theorem seed_calls (n : ℕ) : stackCalls (seed n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seed,stackCalls,ih]

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | seed => rw [machine,seed_calls]; exact le_max_left ..
  | read p => rw [machine,relocate_calls]; exact (RecipeLengthTM2.stack_calls p).trans (le_max_right ..)
  | work p =>
    rw [machine,relocate_calls]
    exact (RecipeWorkspaceTM2.stack_calls p).trans ((by decide : 1≤2).trans (le_max_right ..))
  | done => exact Nat.zero_le _

private theorem length_original (s : Stacks) :
    project lengthLayout s RecipeLengthTM2.Bank.original=s Bank.original := by
  change (s Bank.original).map id=s Bank.original
  rw [List.map_id_fun]; rfl

private theorem length_saved (s : Stacks) :
    project lengthLayout s RecipeLengthTM2.Bank.saved=s Bank.saved := by
  change (s Bank.saved).map id=s Bank.saved
  rw [List.map_id_fun]; rfl

private theorem length_reversed (s : Stacks) :
    project lengthLayout s RecipeLengthTM2.Bank.reversed=s Bank.reversed := by
  change (s Bank.reversed).map id=s Bank.reversed
  rw [List.map_id_fun]; rfl

private theorem length_count (s : Stacks) :
    project lengthLayout s RecipeLengthTM2.Bank.count=s Bank.count := by
  change (s Bank.count).map id=s Bank.count
  rw [List.map_id_fun]; rfl

private theorem length_output (s : Stacks) :
    project lengthLayout s RecipeLengthTM2.Bank.output=s Bank.output := by
  change (s Bank.output).map id=s Bank.output
  rw [List.map_id_fun]; rfl

private theorem work_ell (s : Stacks) :
    project workLayout s RecipeWorkspaceTM2.Bank.ell=s Bank.count := by
  change (s Bank.count).map id=s Bank.count
  rw [List.map_id_fun]; rfl

private theorem work_rounds (s : Stacks) :
    project workLayout s RecipeWorkspaceTM2.Bank.rounds=s Bank.rounds := by
  change (s Bank.rounds).map id=s Bank.rounds
  rw [List.map_id_fun]; rfl

private theorem work_saveEll (s : Stacks) :
    project workLayout s RecipeWorkspaceTM2.Bank.saveEll=s Bank.saveEll := by
  change (s Bank.saveEll).map id=s Bank.saveEll
  rw [List.map_id_fun]; rfl

private theorem work_saveRounds (s : Stacks) :
    project workLayout s RecipeWorkspaceTM2.Bank.saveRounds=s Bank.saveRounds := by
  change (s Bank.saveRounds).map id=s Bank.saveRounds
  rw [List.map_id_fun]; rfl

private theorem work_width (s : Stacks) :
    project workLayout s RecipeWorkspaceTM2.Bank.width=s Bank.width := by
  change (s Bank.width).map id=s Bank.width
  rw [List.map_id_fun]; rfl

theorem encoded_prefix {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    let T := (8*w+7)+(RecipeWorkspaceTapeMachine.price ell (A+1)+1)+2
    ∃ n≤T, ∃ v, Ticks (TM2.step (machine A)) n (input s)
      ⟨none,v,owned s (bits ell R) ell (A+1) (ell*(A+1)+5)⟩ := by
  intro s ell T
  let z : Cfg := ⟨some (.read ⟨.wire,.read⟩),none,owned s [] 0 (A+1) 0⟩
  obtain ⟨n,hn,v,ht⟩ := RecipeLengthTM2.encoded_length hR
  have he : Related lengthLayout Phase.read (fun _ => .work .outer) (RecipeLengthTM2.input s) z := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> first
    | rw [length_original]; rfl
    | rw [length_saved]; rfl
    | rw [length_reversed]; rfl
    | rw [length_count]; rfl
    | rw [length_output]; rfl
  obtain ⟨st,hs,hw,hf⟩ := halt_to_next lengthLayout Phase.read (fun _ => .work .outer)
    RecipeLengthTM2.machine (machine A) (fun _ => rfl) ht he
  let p : Cfg := ⟨some (.work .outer),v,st⟩
  have hW : Related workLayout Phase.work (fun _ => .done)
      (RecipeWorkspaceTM2.active (RecipeWorkspaceTapeMachine.start (List.replicate ell ())
        (List.replicate (A+1) ())) v) p := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | ell =>
      rw [work_ell]
      have ec := congrFun hw RecipeLengthTM2.Bank.count
      rw [length_count] at ec
      exact ec
    | rounds | saveEll | saveRounds | width =>
      first | rw [work_rounds] | rw [work_saveEll] | rw [work_saveRounds] | rw [work_width]
      apply hf
      intro k
      cases k <;> decide
  obtain ⟨k,hk,v',hK⟩ := RecipeWorkspaceTM2.encoded_width ell (A+1) v
  obtain ⟨streams,hS,hP,hF⟩ := halt_to_next workLayout Phase.work (fun _ => .done)
    RecipeWorkspaceTM2.machine (machine A) (fun _ => rfl) hK hW
  have hstreams : streams=owned s (bits ell R) ell (A+1) (ell*(A+1)+5) := by
    funext b
    cases b with
    | count | rounds | saveEll | saveRounds | width =>
      first
      | have e := congrFun hP RecipeWorkspaceTM2.Bank.ell; rw [work_ell] at e; exact e
      | have e := congrFun hP RecipeWorkspaceTM2.Bank.rounds; rw [work_rounds] at e; exact e
      | have e := congrFun hP RecipeWorkspaceTM2.Bank.saveEll; rw [work_saveEll] at e; exact e
      | have e := congrFun hP RecipeWorkspaceTM2.Bank.saveRounds; rw [work_saveRounds] at e; exact e
      | have e := congrFun hP RecipeWorkspaceTM2.Bank.width; rw [work_width] at e; exact e
    | original | saved | reversed | output =>
      rw [hF _ (by intro k; cases k <;> decide)]
      first
      | have e := congrFun hw RecipeLengthTM2.Bank.original; rw [length_original] at e; exact e
      | have e := congrFun hw RecipeLengthTM2.Bank.saved; rw [length_saved] at e; exact e
      | have e := congrFun hw RecipeLengthTM2.Bank.reversed; rw [length_reversed] at e; exact e
      | have e := congrFun hw RecipeLengthTM2.Bank.output; rw [length_output] at e; exact e
  have fin : Ticks (TM2.step (machine A)) 1 ⟨some .done,v',streams⟩ ⟨none,v',streams⟩ :=
    ticks_one rfl
  refine ⟨1+n+k+1,by dsimp [T];omega,v',?_⟩
  rw [←hstreams]
  exact ticks_join (ticks_join (ticks_join (ticks_one (seed_input A s)) hs) hS) fin

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S := by
  have h : TM2.Supports (machine A) Finset.univ := ⟨Finset.mem_univ _,fun q _ => stmt_support _⟩
  exact ⟨_,tr_supports (machine A) h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit Bank.original bs)

theorem tape_input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) Bank.original bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k <;> first | exact le_rfl | exact Nat.zero_le _

def prefixTicks (A w : ℕ) :=
  (8*w+7)+((A+1)*(5*(w+1)+6)+9)+2

def tapePolynomial (A w : ℕ) :=
  let T := prefixTicks A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem encoded_prefix_one_tape {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial A w, ∃ v,
      TrCfg ⟨none,v,owned s (bits ell R) ell (A+1) (ell*(A+1)+5)⟩ z ∧
      Ticks (TM1.step (tr (machine A))) t (tapeInput s) z := by
  intro s ell
  obtain ⟨n,hn,v,h⟩ := encoded_prefix (A := A) hR
  have he : ell≤w+1 := by
    by_cases hz : R=0
    · subst R
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  have ht : n≤prefixTicks A w := hn.trans (by
    unfold RecipeWorkspaceTapeMachine.price prefixTicks
    have h5 : (A+1)*(5*inputLength R+6)≤(A+1)*(5*(w+1)+6) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold RecipeWorkspaceTapeMachine.price at hn
    omega)
  have hb : Bounded (input s).stk w := by
    rw [←bits_length w R]
    exact input_bound s
  let B := max (A+1) 2
  obtain ⟨z,k,hk,hz,run⟩ := CountedStackCompiler.translate_run (machine A) h
    (tape_input_related s) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B ht
  have ho : 2*(w+n*B)+3≤2*(w+prefixTicks A w*B)+3 := by omega
  change ∃ z, ∃ k≤prefixTicks A w*(1+B*(2*(w+prefixTicks A w*B)+3)), ∃ v, _
  exact ⟨z,k,hk.trans (Nat.mul_le_mul ht (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),v,hz,run⟩

end Patience.Orders.Query.ChosenOrderPrefixTM2
