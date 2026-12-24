module
public import Patience.OrdersChosenOrderDepthTM2

/-! # Exact packed original depth computation on one standard tape -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderDepthTM2
open Turing Turing.TM2to1
open Patience.Orders.Binary CountedTapeShuttle CountedStackCompiler
open ConditionalTM2 (Ticks)

private instance : Finite RecipePowerLoopTM2.Phase := by
  let f : RecipePowerLoopTM2.Phase → Bool ⊕ (Bool × SqrtSquareWireTM2.Phase) ⊕ (Bool × MultiplicationTM2.Phase) ⊕ Bool ⊕ Bool
    | .ready x0 => .inl x0
    | .wire x0 x1 => .inr (.inl (x0,x1))
    | .mul x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .clear x0 => .inr (.inr (.inr (.inl x0)))
    | .done x0 => .inr (.inr (.inr (.inr (x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipePowerTM2.Phase := by
  let f : RecipePowerTM2.Phase → SpanWordTransformTM2.Phase ⊕ RecipePowerLoopTM2.Phase ⊕ Unit
    | .lit x0 => .inl x0
    | .pow x0 => .inr (.inl x0)
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeReserveBasePrefixTM2.Phase := by
  let f : RecipeReserveBasePrefixTM2.Phase → Bool ⊕ RecipeWorkspaceTM2.Phase ⊕ Bool ⊕ SpanWordTransformTM2.Phase ⊕ RecipePowerTM2.Phase ⊕ Unit
    | .seed x0 => .inl x0
    | .work x0 => .inr (.inl x0)
    | .trim x0 => .inr (.inr (.inl x0))
    | .lit x0 => .inr (.inr (.inr (.inl x0)))
    | .pow x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .done => .inr (.inr (.inr (.inr (.inr (())))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite CapScaleTM2.Phase := by
  let f : CapScaleTM2.Phase → SpanWordTransformTM2.Phase ⊕ SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase ⊕ Unit
    | .lit x0 => .inl x0
    | .wire x0 => .inr (.inl x0)
    | .mul x0 => .inr (.inr (.inl x0))
    | .done => .inr (.inr (.inr (())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveBaseTM2.Phase := by
  let f : RecipeReserveBaseTM2.Phase → RecipeReserveBasePrefixTM2.Phase ⊕ Bool ⊕ (Bool × CapIncrementTM2.Phase) ⊕ (Bool × CapScaleTM2.Phase) ⊕ Bool
    | .pref x0 => .inl x0
    | .prepare x0 => .inr (.inl x0)
    | .incr x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .scale x0 x1 => .inr (.inr (.inr (.inl (x0,x1))))
    | .done x0 => .inr (.inr (.inr (.inr (x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveNodeTM2.Phase := by
  let f : RecipeReserveNodeTM2.Phase → RecipeReserveBaseTM2.Phase ⊕ (Bool × Fin 13) ⊕ (Bool × RecipePowerTM2.Phase) ⊕ (Bool × Bool × RecipeReserveReturnStack.Phase) ⊕ Bool
    | .prev x0 => .inl x0
    | .seed x0 x1 => .inr (.inl (x0,x1))
    | .pow x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .pack x0 x1 x2 => .inr (.inr (.inr (.inl (x0,x1,x2))))
    | .done x0 => .inr (.inr (.inr (.inr (x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveDescentTM2.Phase := by
  let f : RecipeReserveDescentTM2.Phase → RecipeReserveNodeTM2.Phase ⊕ (Bool × Fin 7) ⊕ Unit
    | .node x0 => .inl x0
    | .clear x0 x1 => .inr (.inl (x0,x1))
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveUnwindTM2.Phase := by
  let f : RecipeReserveUnwindTM2.Phase → RecipeReserveReturnStack.Phase ⊕ SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase ⊕ Unit ⊕ Unit ⊕ Unit
    | .frame x0 => .inl x0
    | .wire x0 => .inr (.inl x0)
    | .mul x0 => .inr (.inr (.inl x0))
    | .left => .inr (.inr (.inr (.inl ())))
    | .right => .inr (.inr (.inr (.inr (.inl ()))))
    | .done => .inr (.inr (.inr (.inr (.inr (())))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveTM2.Phase := by
  let f : RecipeReserveTM2.Phase → Unit ⊕ RecipeReserveDescentTM2.Phase ⊕ Unit ⊕ Unit ⊕ SpanWordTransformTM2.Phase ⊕ Bool ⊕ (Bool × RecipeReserveUnwindTM2.Phase) ⊕ Bool
    | .ready => .inl ()
    | .desc x0 => .inr (.inl x0)
    | .bumpLevel => .inr (.inr (.inl ()))
    | .bumpDepth => .inr (.inr (.inr (.inl ())))
    | .lit x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .back x0 => .inr (.inr (.inr (.inr (.inr (.inl x0)))))
    | .unwind x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1)))))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (x0)))))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeStockTestTailTM2.Phase := by
  let f : RecipeStockTestTailTM2.Phase → SpanPacketTM2.Phase ⊕ Unit ⊕ ConditionalTM2.Phase ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool
    | .packet x0 => .inl x0
    | .reset => .inr (.inl ())
    | .borrow x0 => .inr (.inr (.inl x0))
    | .flag => .inr (.inr (.inr (.inl ())))
    | .clearReserve x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .clearSelected x0 => .inr (.inr (.inr (.inr (.inr (.inl x0)))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr (.inr (x0))))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeStockTestTM2.Phase := by
  let f : RecipeStockTestTM2.Phase → RecipeReserveTM2.Phase ⊕ (Bool × RecipeStockTestTailTM2.Phase) ⊕ Unit
    | .reserve x0 => .inl x0
    | .test x0 x1 => .inr (.inl (x0,x1))
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeStockChooserTM2.Phase := by
  let f : RecipeStockChooserTM2.Phase → Bool ⊕ (Bool × RecipeStockTestTM2.Phase) ⊕ Bool ⊕ Bool
    | .ready x0 => .inl x0
    | .trial x0 x1 => .inr (.inl (x0,x1))
    | .lower x0 => .inr (.inr (.inl x0))
    | .done x0 => .inr (.inr (.inr (x0)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite Phase := by
  let f : Phase → ChosenOrderStockFrameTM2.Phase ⊕ (Bool × RecipeStockChooserTM2.Phase) ⊕ Unit
    | .prev x0 => .inl x0
    | .choose x0 x1 => .inr (.inl (x0,x1))
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

instance nodeSymbols : ∀ k : RecipeReserveNodeTM2.Bank, Fintype (RecipeReserveNodeTM2.Alphabet k) := by
  intro k
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k => exact inferInstanceAs (Fintype Unit)
      | inr k =>
        cases k with
        | inl k => exact inferInstanceAs (Fintype Bool)
        | inr k => exact RecipePowerTM2.bankSymbols k
    | inr k => cases k <;> exact inferInstanceAs (Fintype Bool)
  | inr k =>
    cases k with
    | inl k => exact RecipePowerTM2.bankSymbols k
    | inr k => exact inferInstanceAs (Fintype (Option Bool))

instance reserveSymbols : ∀ k : RecipeReserveTM2.Bank,Fintype (RecipeReserveTM2.Alphabet k) := by
  intro k
  cases k with
  | inl k => exact nodeSymbols k
  | inr k =>
    cases k with
    | remaining | depth => exact inferInstanceAs (Fintype Unit)
    | _ => exact inferInstanceAs (Fintype Bool)

instance bankSymbols : ∀ k : Bank,Fintype (Alphabet k)
  | .inl k => ChosenOrderStockFrameTM2.bankSymbols k
  | .inr (.inl _) => inferInstanceAs (Fintype Unit)
  | .inr (.inr (.inl k)) => reserveSymbols k
  | .inr (.inr (.inr _)) => inferInstanceAs (Fintype Bool)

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
  TM1.init (trInit (.inl (.inl (.inl (.inl (.inl (.inl .original)))))) bs)

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register)
    (.inl (.inl (.inl (.inl (.inl (.inl .original)))))) bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k with
  | inr k => exact Nat.zero_le _
  | inl k =>
    cases k with
    | inr k => exact Nat.zero_le _
    | inl k =>
      cases k with
      | inr k => exact Nat.zero_le _
      | inl k =>
        cases k with
        | inr k => cases k <;> exact Nat.zero_le _
        | inl k =>
          cases k with
          | inr k => cases k <;> exact Nat.zero_le _
          | inl k =>
            cases k with
            | inr k => cases k <;> exact Nat.zero_le _
            | inl k => cases k <;> first | exact le_rfl | exact Nat.zero_le _

def tapePolynomial (A w : ℕ) :=
  let T := widthTicks A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem encoded_depth_one_tape {A w R : ℕ} (hR : R<2^w) :
    let L := lastLevel A R+1
    let W := W L R
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial A w, ∃ s' : Stacks, ∃ a b,
      TrCfg ⟨none,some b,s'⟩ z ∧ Ticks (TM1.step (tr (machine A))) t (tapeInput (bits w R)) z ∧
      depthOut s' a b=List.replicate (depth A R) () ∧
      s' (.inl oldTemplate)=List.replicate W false ∧ s' (.inl oldCap)=bits W R := by
  intro L W
  obtain ⟨n,hn,st,a,b,hN,hOut,hT,hR'⟩ := encoded_depth (A := A) hR
  have hb : Bounded (input (bits w R)).stk w := by
    simpa only [bits_length] using input_bound (bits w R)
  let B := max (A+1) 2
  obtain ⟨z,t,ht,hZ,hRun⟩ := CountedStackCompiler.translate_run (machine A) hN
    (input_related (bits w R)) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B hn
  have ho : 2*(w+n*B)+3≤2*(w+widthTicks A w*B)+3 := by omega
  change ∃ z, ∃ t≤widthTicks A w*(1+B*(2*(w+widthTicks A w*B)+3)), ∃ s', _
  exact ⟨z,t,ht.trans (Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),
    st,a,b,hZ,hRun,hOut,hT,hR'⟩

end Patience.Orders.Query.ChosenOrderDepthTM2
