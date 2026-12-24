module
public import Patience.OrdersChosenOrderLengthTM2
public import Patience.OrdersCapWidthTM2
public import Patience.OrdersSpanWordTransformTM2

/-! # Real original source literal-nine and divisor-width prefix
Reuse exactly the existing zero-test bank, preserve it and all earlier
physical banks, and generate the widened divisor and its unary mask.
The side of the previous numeric length is finite control state. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderDivisorTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev Pref := ChosenOrderLengthTM2.Bank
inductive Scratch | save | reverse | literal | widthTemp | divisor | width
deriving DecidableEq, Repr, Fintype

abbrev Bank := Pref ⊕ Scratch
abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderLengthTM2.Alphabet k
  | .inr .width => Unit
  | .inr _ => Bool

abbrev Register := ChosenOrderLengthTM2.Register
inductive Phase
  | pref (p : ChosenOrderLengthTM2.Phase)
  | lit (side : Bool) (p : SpanWordTransformTM2.Phase)
  | wide (side : Bool) (p : CapWidthTM2.Phase)
  | done (side : Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

instance : Inhabited Phase := ⟨.pref (.pref (.pref .seed))⟩

def zeroTest : Pref := .inl (.inr .zero1)

def prefLayout : Layout ChosenOrderLengthTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .inl zeroTest
  | .save => .inr .save
  | .rev => .inr .reverse
  | .out => .inr .literal

def widthSlot : CapWidthTM2.Bank → Bank
  | .source => .inr .literal
  | .scratch => .inr .widthTemp
  | .output => .inr .divisor
  | .count => .inr .width

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h; cases a <;> cases b <;> simp_all [litSlot]⟩,
    fun k => match k with
      | .src | .save | .rev | .out => Equiv.refl Bool⟩

def widthLayout : Layout CapWidthTM2.Alphabet Alphabet :=
  ⟨⟨widthSlot,by intro a b h; cases a <;> cases b <;> simp_all [widthSlot]⟩,
    fun k => match k with
      | .source | .scratch | .output => Equiv.refl Bool
      | .count => Equiv.refl Unit⟩

def machine (A : ℕ) : Phase → Stmt
  | .pref p => relocate prefLayout Phase.pref (fun r => .lit (r.getD false) (.take (.literal 9)))
      (ChosenOrderLengthTM2.machine A p)
  | .lit b p => relocate litLayout (Phase.lit b) (fun _ => .wide b (.scan,1)) (SpanWordTransformTM2.machine p)
  | .wide b p => relocate widthLayout (Phase.wide b) (fun _ => .done b) (CapWidthTM2.machine p)
  | .done b => .load (fun _ => some b) .halt

def input (bs : List Bool) : Cfg := TM2.init (.inl (.inl (.inl .original))) bs

theorem prefView (s : Stacks) (k : Pref) : project prefLayout s k=s (.inl k) := by
  change (s (.inl k)).map id=s (.inl k)
  rw [List.map_id_fun];rfl

private theorem lit_src (s : Stacks) :
    project litLayout s SpanWordTransformTM2.Bank.src=s (litSlot SpanWordTransformTM2.Bank.src) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem lit_save (s : Stacks) :
    project litLayout s SpanWordTransformTM2.Bank.save=s (litSlot SpanWordTransformTM2.Bank.save) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem lit_rev (s : Stacks) :
    project litLayout s SpanWordTransformTM2.Bank.rev=s (litSlot SpanWordTransformTM2.Bank.rev) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem lit_out (s : Stacks) :
    project litLayout s SpanWordTransformTM2.Bank.out=s (litSlot SpanWordTransformTM2.Bank.out) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem width_source (s : Stacks) :
    project widthLayout s CapWidthTM2.Bank.source=s (widthSlot CapWidthTM2.Bank.source) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem width_scratch (s : Stacks) :
    project widthLayout s CapWidthTM2.Bank.scratch=s (widthSlot CapWidthTM2.Bank.scratch) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem width_output (s : Stacks) :
    project widthLayout s CapWidthTM2.Bank.output=s (widthSlot CapWidthTM2.Bank.output) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem width_count (s : Stacks) :
    project widthLayout s CapWidthTM2.Bank.count=s (widthSlot CapWidthTM2.Bank.count) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem encoded_prefix {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    let W := ell*(A+1)+5
    let side := RecipeUnaryValueTM2.flipAfter ell false
    ∃ k≤ChosenOrderLengthTM2.prefixTicks A w+12*W+11, ∃ s' : Stacks,
      Ticks (TM2.step (machine A)) k (input s) ⟨none,some side,s'⟩ ∧
      s' (.inr .divisor)=bits (W+1) 9 ∧ s' (.inr .width)=List.replicate (W+1) () ∧
      project ChosenOrderLengthTM2.numberLayout (project prefLayout s')=
        RecipeUnaryValueTM2.owned side [] (bits W ell) [] [] ∧
      (∀ j : ChosenOrderLengthTM2.Pref, (∀ b, Sum.inl j≠ChosenOrderLengthTM2.slot b) →
        s' (.inl (.inl j))=ChosenOrderSeedsTM2.owned s (bits ell R) ell (A+1) W j) := by
  intro s ell W side
  obtain ⟨n,hn,st,hN,hP,hF⟩ := ChosenOrderLengthTM2.encoded_prefix (A := A) hR
  have hnp : n≤ChosenOrderLengthTM2.prefixTicks A w := hn.trans (by
    have hlen : inputLength R≤w+1 := by
      by_cases hz : R=0
      · subst R
        exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
    unfold ChosenOrderLengthTM2.prefixTicks
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hlen
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)) _)) _) _)
  have ha : Related prefLayout Phase.pref (fun r => .lit (r.getD false) (.take (.literal 9)))
      (ChosenOrderLengthTM2.input s) (input s) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [prefView]
    cases k with
    | inl k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl
  obtain ⟨sa,hA,hPa,hFa⟩ := halt_to_next prefLayout Phase.pref
    (fun r => .lit (r.getD false) (.take (.literal 9))) (ChosenOrderLengthTM2.machine A)
    (machine A) (fun _ => rfl) hN ha
  let z0 := List.replicate W false
  let c : Cfg := ⟨some (.lit side (.take (.literal 9))),some side,sa⟩
  have hz : st zeroTest=z0 := hF (.inr .zero1) (by
    intro b
    cases b with
    | todo => decide
    | cap p => cases p <;> decide)
  have hb : Related litLayout (Phase.lit side) (fun _ => .wide side (.scan,1))
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 9) z0) (some side)) c := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | src =>
      rw [lit_src]
      have e := congrFun hPa zeroTest
      rw [prefView] at e
      exact e.trans hz
    | _ =>
      first | rw [lit_save] | rw [lit_rev] | rw [lit_out]
      apply hFa
      intro k e
      cases e
  obtain ⟨m,hm,v,hM⟩ := SpanWordTransformTM2.encoded_literal 9 z0 (some side)
  simp only [z0,List.length_replicate] at hm
  obtain ⟨sb,hB,hPb,hFb⟩ := halt_to_next litLayout (Phase.lit side) (fun _ => .wide side (.scan,1))
    SpanWordTransformTM2.machine (machine A) (fun _ => rfl) hM hb
  let q : Cfg := ⟨some (.wide side (.scan,1)),v,sb⟩
  let ys := bits W 9
  have hFb' : ∀ j, (∀ k, j≠litLayout.slot k) → sb j=sa j := hFb
  have hc : Related widthLayout (Phase.wide side) (fun _ => .done side)
      (CapWidthTM2.active (CapWidthMachine.start 1 ys) v) q := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | source =>
      rw [width_source]
      have e := congrFun hPb SpanWordTransformTM2.Bank.out
      rw [lit_out] at e
      change sb (.inr .literal)=bits W 9
      change sb (.inr .literal)=bits z0.length 9 at e
      rw [show z0.length=W from List.length_replicate ..] at e
      exact e
    | _ =>
      first | rw [width_scratch] | rw [width_output] | rw [width_count]
      first
      | exact (hFb' (.inr .widthTemp) (by intro k; cases k <;> decide)).trans
          (hFa _ (by intro k e; cases e))
      | exact (hFb' (.inr .divisor) (by intro k; cases k <;> decide)).trans
          (hFa _ (by intro k e; cases e))
      | exact (hFb' (.inr .width) (by intro k; cases k <;> decide)).trans
          (hFa _ (by intro k e; cases e))
  obtain ⟨m',hm',v',hM'⟩ := CapWidthTM2.encoded_width 1 ys v
  simp only [ys,bits_length,Fin.val_one] at hm'
  obtain ⟨sc,hC,hPc,hFc⟩ := halt_to_next widthLayout (Phase.wide side) (fun _ => .done side)
    CapWidthTM2.machine (machine A) (fun _ => rfl) hM' hc
  have hPres : project prefLayout sc=st := by
    funext k
    rw [prefView]
    have c0 := hFc (.inl k) (by intro j; cases j <;> intro e <;> cases e)
    have a0 := congrFun hPa k
    rw [prefView] at a0
    by_cases h : k=zeroTest
    · subst k
      have e := congrFun hPb SpanWordTransformTM2.Bank.src
      rw [lit_src] at e
      exact c0.trans (e.trans hz.symm)
    · have b0 := hFb' (.inl k) (by
        intro j
        cases j with
        | src => intro e; exact h (Sum.inl.inj e)
        | _ => intro e; cases e)
      exact c0.trans (b0.trans a0)
  have hDiv := congrFun hPc CapWidthTM2.Bank.output
  have hWidth := congrFun hPc CapWidthTM2.Bank.count
  rw [width_output] at hDiv
  rw [width_count] at hWidth
  have hfit : 9<2^W := (RecipeLevelsMachine.work_width_fits A ell).2.2.2.1
  have hd : sc (.inr .divisor)=bits (W+1) 9 := by
    simpa only [widthSlot,CapWidthTM2.bank,ys,Fin.val_one,SpanPacketMachine.high_zeros hfit] using hDiv
  have hw : sc (.inr .width)=List.replicate (W+1) () := by
    simpa only [widthSlot,CapWidthTM2.bank,ys,Fin.val_one,bits_length] using hWidth
  have hStop : Ticks (TM2.step (machine A)) 1 ⟨some (.done side),v',sc⟩ ⟨none,some side,sc⟩ :=
    ticks_one rfl
  refine ⟨n+m+m'+1,by omega,sc,ticks_join (ticks_join (ticks_join hA hB) hC) hStop,hd,hw,?_,?_⟩
  · rwa [hPres]
  · intro j hj
    have e := congrFun hPres (.inl j)
    rw [prefView] at e
    exact e.trans (hF j hj)

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
open CountedStackCompiler (stackCalls Bounded)

def phaseCode : Phase →
    Fin 4 × Bool × (Option ChosenOrderLengthTM2.Phase × Option SpanWordTransformTM2.Phase × Option CapWidthTM2.Phase)
  | .pref q => (0,false,some q,none,none)
  | .lit b q => (1,b,none,some q,none)
  | .wide b q => (2,b,none,none,some q)
  | .done b => (3,b,none,none,none)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => ChosenOrderLengthTM2.bankSymbols k
  | .inr .width => inferInstanceAs (Fintype Unit)
  | .inr .save | .inr .reverse | .inr .literal | .inr .widthTemp | .inr .divisor => inferInstanceAs (Fintype Bool)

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
  have h : 1≤max (A+1) 2 := (by decide : 1≤2).trans (le_max_right ..)
  cases p with
  | pref q => rw [machine,relocate_calls]; exact ChosenOrderLengthTM2.stack_calls A q
  | lit b q => rw [machine,relocate_calls]; exact (SpanWordTransformTM2.stack_calls q).trans h
  | wide b q => rw [machine,relocate_calls]; exact (CapWidthTM2.stack_calls q).trans h
  | done => exact Nat.zero_le _

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit (.inl (.inl (.inl .original))) bs)

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) (.inl (.inl (.inl .original))) bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k => cases k <;> first | exact le_rfl | exact Nat.zero_le _
      | inr k => cases k <;> exact Nat.zero_le _
    | inr k => cases k <;> exact Nat.zero_le _
  | inr k => cases k <;> exact Nat.zero_le _

def prefixTicks (A w : ℕ) :=
  ChosenOrderLengthTM2.prefixTicks A w+12*((w+1)*(A+1)+5)+11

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
      TrCfg ⟨none,some side,s'⟩ z ∧ Ticks (TM1.step (tr (machine A))) t (tapeInput s) z ∧
      s' (.inr .divisor)=bits (W+1) 9 ∧ s' (.inr .width)=List.replicate (W+1) () ∧
      project ChosenOrderLengthTM2.numberLayout (project prefLayout s')=
        RecipeUnaryValueTM2.owned side [] (bits W ell) [] [] ∧
      (∀ j : ChosenOrderLengthTM2.Pref, (∀ b, Sum.inl j≠ChosenOrderLengthTM2.slot b) →
        s' (.inl (.inl j))=ChosenOrderSeedsTM2.owned s (bits ell R) ell (A+1) W j) := by
  intro s ell W side
  obtain ⟨n,hn,st,hN,hD,hW,hP,hF⟩ := encoded_prefix (A := A) hR
  have hlen : ell≤w+1 := by
    by_cases hz : R=0
    · subst R
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  have hn' : n≤prefixTicks A w := hn.trans (by
    change ChosenOrderLengthTM2.prefixTicks A w+12*W+11≤_
    unfold prefixTicks W
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)) _) _)
  have hb : Bounded (input s).stk w := by simpa only [s,bits_length] using input_bound s
  let B := max (A+1) 2
  obtain ⟨z,t,ht,hZ,hT⟩ := CountedStackCompiler.translate_run (machine A) hN
    (input_related s) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B hn'
  have ho : 2*(w+n*B)+3≤2*(w+prefixTicks A w*B)+3 := by omega
  change ∃ z, ∃ t≤prefixTicks A w*(1+B*(2*(w+prefixTicks A w*B)+3)), ∃ s', _
  exact ⟨z,t,ht.trans (Nat.mul_le_mul hn' (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),
    st,hZ,hT,hD,hW,hP,hF⟩

end Patience.Orders.Query.ChosenOrderDivisorTM2
