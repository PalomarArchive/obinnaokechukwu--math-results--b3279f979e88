module
public import Patience.OrdersChosenOrderPrefixTM2
public import Patience.OrdersRecipeZeroSeedsTM2

/-! # Linked chosen-order prefix through literal work-word zero seeds
The work-width output bank is the consumed input to the zero-seed
stage. A separate physical width bank and three separate zero
bit banks are produced. Other live prefix banks are preserved. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderSeedsTM2
open Turing Function Patience.Orders.Binary
open StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)

inductive NewBank | width | zero0 | zero1 | zero2
deriving DecidableEq, Repr, Fintype

abbrev Bank := ChosenOrderPrefixTM2.Bank ⊕ NewBank
abbrev NewAlphabet : NewBank → Type
  | .width => Unit
  | _ => Bool

abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderPrefixTM2.Alphabet k
  | .inr k => NewAlphabet k

inductive Phase
  | pref (p : ChosenOrderPrefixTM2.Phase)
  | zero (p : RecipeZeroSeedsTM2.Phase)
  | done

instance : Finite Phase := by
  let f : Phase → ChosenOrderPrefixTM2.Phase ⊕ (RecipeZeroSeedsTM2.Phase ⊕ Unit)
    | .pref q => .inl q
    | .zero q => .inr (.inl q)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance phaseInitial : Inhabited Phase := ⟨.pref .seed⟩
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => ChosenOrderPrefixTM2.bankSymbols k
  | .inr .width => (inferInstance : Fintype Unit)
  | .inr .zero0 | .inr .zero1 | .inr .zero2 => (inferInstance : Fintype Bool)

abbrev Register := ChosenOrderPrefixTM2.Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def layout : Layout ChosenOrderPrefixTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def zeroSlot : RecipeZeroSeedsTM2.Bank → Bank
  | .raw => .inl .width
  | .width => .inr .width
  | .zero0 => .inr .zero0
  | .zero1 => .inr .zero1
  | .zero2 => .inr .zero2

def zeroLayout : Layout RecipeZeroSeedsTM2.Alphabet Alphabet :=
  ⟨⟨zeroSlot,by intro a b h; cases a <;> cases b <;> simp_all [zeroSlot]⟩,
    fun k => match k with
      | .raw | .width => Equiv.refl Unit
      | .zero0 | .zero1 | .zero2 => Equiv.refl Bool⟩

def machine (A : ℕ) : Phase → Stmt
  | .pref p => relocate layout Phase.pref (fun _ => .zero .read) (ChosenOrderPrefixTM2.machine A p)
  | .zero p => relocate zeroLayout Phase.zero (fun _ => .done) (RecipeZeroSeedsTM2.machine p)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init (.inl .original) bs

def owned (raw normalized : List Bool) (ell n width : ℕ) : Stacks
  | .inl k => ChosenOrderPrefixTM2.owned raw normalized ell n 0 k
  | .inr .width => List.replicate width ()
  | .inr .zero0 | .inr .zero1 | .inr .zero2 => List.replicate width false

theorem prefixView (s : Stacks) (k : ChosenOrderPrefixTM2.Bank) :
    project layout s k=s (.inl k) := by
  change (s (.inl k)).map id=s (.inl k)
  rw [List.map_id_fun]; rfl

private theorem zero_raw (s : Stacks) :
    project zeroLayout s RecipeZeroSeedsTM2.Bank.raw=s (.inl .width) := by
  change (s (.inl .width)).map id=s (.inl .width)
  rw [List.map_id_fun]; rfl

private theorem zero_width (s : Stacks) :
    project zeroLayout s RecipeZeroSeedsTM2.Bank.width=s (.inr .width) := by
  change (s (.inr .width)).map id=s (.inr .width)
  rw [List.map_id_fun]; rfl

private theorem zero_zero0 (s : Stacks) :
    project zeroLayout s RecipeZeroSeedsTM2.Bank.zero0=s (.inr .zero0) := by
  change (s (.inr .zero0)).map id=s (.inr .zero0)
  rw [List.map_id_fun]; rfl

private theorem zero_zero1 (s : Stacks) :
    project zeroLayout s RecipeZeroSeedsTM2.Bank.zero1=s (.inr .zero1) := by
  change (s (.inr .zero1)).map id=s (.inr .zero1)
  rw [List.map_id_fun]; rfl

private theorem zero_zero2 (s : Stacks) :
    project zeroLayout s RecipeZeroSeedsTM2.Bank.zero2=s (.inr .zero2) := by
  change (s (.inr .zero2)).map id=s (.inr .zero2)
  rw [List.map_id_fun]; rfl

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | pref p => rw [machine,relocate_calls]; exact ChosenOrderPrefixTM2.stack_calls A p
  | zero p =>
    rw [machine,relocate_calls]
    exact (RecipeZeroSeedsTM2.stack_calls p).trans ((by decide : 1≤2).trans (le_max_right ..))
  | done => exact Nat.zero_le _

theorem encoded_prefix {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    let W := ell*(A+1)+5
    let T := (8*w+7)+(RecipeWorkspaceTapeMachine.price ell (A+1)+1)+2+(5*W+2)+1
    ∃ k≤T, ∃ v, Ticks (TM2.step (machine A)) k (input s)
      ⟨none,v,owned s (bits ell R) ell (A+1) W⟩ := by
  intro s ell W T
  obtain ⟨n,hn,v,ht⟩ := ChosenOrderPrefixTM2.encoded_prefix (A := A) hR
  have hp : Related layout Phase.pref (fun _ => .zero .read)
      (ChosenOrderPrefixTM2.input s) (input s) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [prefixView]
    cases k <;> rfl
  obtain ⟨st,hs,hp,hf⟩ := halt_to_next layout Phase.pref (fun _ => .zero .read)
    (ChosenOrderPrefixTM2.machine A) (machine A) (fun _ => rfl) ht hp
  let z : Cfg := ⟨some (.zero .read),v,st⟩
  have hz : Related zeroLayout Phase.zero (fun _ => .done)
      (RecipeZeroSeedsTM2.active (RecipeZeroSeedsMachine.start (List.replicate W ())) v) z := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | raw =>
      rw [zero_raw]
      have eq := congrFun hp ChosenOrderPrefixTM2.Bank.width
      rw [prefixView] at eq
      exact eq
    | width | zero0 | zero1 | zero2 =>
      first | rw [zero_width] | rw [zero_zero0] | rw [zero_zero1] | rw [zero_zero2]
      apply hf
      intro k he
      cases he
  obtain ⟨k,hk,v',hK⟩ := RecipeZeroSeedsTM2.encoded_zero_seeds W v
  obtain ⟨streams,hS,hP,hF⟩ := halt_to_next zeroLayout Phase.zero (fun _ => .done)
    RecipeZeroSeedsTM2.machine (machine A) (fun _ => rfl) hK hz
  have hstreams : streams=owned s (bits ell R) ell (A+1) W := by
    funext b
    cases b with
    | inr b =>
      cases b <;> first
      | have e := congrFun hP RecipeZeroSeedsTM2.Bank.width; rw [zero_width] at e; exact e
      | have e := congrFun hP RecipeZeroSeedsTM2.Bank.zero0; rw [zero_zero0] at e; exact e
      | have e := congrFun hP RecipeZeroSeedsTM2.Bank.zero1; rw [zero_zero1] at e; exact e
      | have e := congrFun hP RecipeZeroSeedsTM2.Bank.zero2; rw [zero_zero2] at e; exact e
    | inl b =>
      cases b with
      | width =>
        have e := congrFun hP RecipeZeroSeedsTM2.Bank.raw
        rw [zero_raw] at e
        exact e
      | _ =>
        rw [hF _ (by intro k; cases k <;> decide)]
        first
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.original; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.saved; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.reversed; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.count; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.output; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.rounds; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.saveEll; rw [prefixView] at e; exact e
        | have e := congrFun hp ChosenOrderPrefixTM2.Bank.saveRounds; rw [prefixView] at e; exact e
  have fin : Ticks (TM2.step (machine A)) 1 ⟨some .done,v',streams⟩ ⟨none,v',streams⟩ :=
    ticks_one rfl
  change n≤(8*w+7)+(RecipeWorkspaceTapeMachine.price ell (A+1)+1)+2 at hn
  refine ⟨n+k+1,by exact Nat.add_le_add_right (Nat.add_le_add hn hk) 1,v',?_⟩
  rw [←hstreams]
  exact ticks_join (ticks_join hs hS) fin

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
  have h : TM2.Supports (machine A) Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports (machine A) h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit (.inl .original) bs)

theorem tape_input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) (.inl .original) bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k with
  | inl k => cases k <;> first | exact le_rfl | exact Nat.zero_le _
  | inr k => cases k <;> exact Nat.zero_le _

def prefixTicks (A w : ℕ) :=
  ChosenOrderPrefixTM2.prefixTicks A w+(5*((w+1)*(A+1)+5)+2)+1

def tapePolynomial (A w : ℕ) :=
  let T := prefixTicks A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem encoded_prefix_one_tape {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    let W := ell*(A+1)+5
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial A w, ∃ v,
      TrCfg ⟨none,v,owned s (bits ell R) ell (A+1) W⟩ z ∧
      Ticks (TM1.step (tr (machine A))) t (tapeInput s) z := by
  intro s ell W
  obtain ⟨n,hn,v,h⟩ := encoded_prefix (A := A) hR
  have he : inputLength R≤w+1 := by
    by_cases hz : R=0
    · subst R
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  have ht : n≤prefixTicks A w := hn.trans (by
    unfold prefixTicks ChosenOrderPrefixTM2.prefixTicks RecipeWorkspaceTapeMachine.price
    have h5 : (A+1)*(5*inputLength R+6)≤(A+1)*(5*(w+1)+6) := Nat.mul_le_mul_left _ (by omega)
    have h7 : inputLength R*(A+1)≤(w+1)*(A+1) := Nat.mul_le_mul_right _ he
    omega)
  have hb : Bounded (input s).stk w := by rw [←bits_length w R]; exact input_bound s
  let B := max (A+1) 2
  obtain ⟨z,k,hk,hz,run⟩ := CountedStackCompiler.translate_run (machine A) h
    (tape_input_related s) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B ht
  have ho : 2*(w+n*B)+3≤2*(w+prefixTicks A w*B)+3 := by omega
  change ∃ z, ∃ k≤prefixTicks A w*(1+B*(2*(w+prefixTicks A w*B)+3)), ∃ v, _
  exact ⟨z,k,hk.trans (Nat.mul_le_mul ht (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),v,hz,run⟩

end Patience.Orders.Query.ChosenOrderSeedsTM2
