module
public import Patience.OrdersRecipeGreedySuffixRecordsTM2

/-! # Finite real control and polynomial clock for the suffix emitter
The actual level advances at most L, where source fit follows from
W L R. Repetition counters are bounded by twelve. The TM1 execution
counts the standard compiler's shuttle with fourteen primitive actions
as the per-step maximum, including finite digit dispatch. -/
@[expose] public section
namespace Patience.Orders.Query
open Turing Turing.TM2to1 Patience.Orders.Binary Function

instance : Finite RecipePowerLoopTM2.Phase := by
  let f : RecipePowerLoopTM2.Phase → Fin 5 × Bool × (Unit ⊕ (SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase)) :=
    fun
    | .ready b => (0,b,.inl ())
    | .wire b p => (1,b,.inr (.inl p))
    | .mul b p => (2,b,.inr (.inr p))
    | .clear b => (3,b,.inl ())
    | .done b => (4,b,.inl ())
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite RecipePowerTM2.Phase := by
  let f : RecipePowerTM2.Phase → SpanWordTransformTM2.Phase ⊕ (RecipePowerLoopTM2.Phase ⊕ Unit) :=
    fun | .lit p => .inl p | .pow p => .inr (.inl p) | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

instance : Finite RecipeRaisedPowerPrefixTM2.Phase := by
  let f : RecipeRaisedPowerPrefixTM2.Phase → Bool ⊕ (RecipeWorkspaceTM2.Phase ⊕ (Fin 5 ⊕
      (SpanWordTransformTM2.Phase ⊕ (RecipePowerTM2.Phase ⊕ Unit)))) :=
    fun | .seed b => .inl b | .work p => .inr (.inl p) | .trim n => .inr (.inr (.inl n))
        | .lit p => .inr (.inr (.inr (.inl p))) | .pow p => .inr (.inr (.inr (.inr (.inl p))))
        | .done => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

instance : Finite RecipePaleyPrepareTM2.Phase := by
  let f : RecipePaleyPrepareTM2.Phase → RecipeRaisedPowerPrefixTM2.Phase ⊕
      (Bool × (Fin 2 ⊕ (CapIncrementTM2.Phase ⊕ (RecipeWorkspaceTM2.Phase ⊕ Fin 5)))) :=
    fun | .pref p => .inl p | .prepare b => .inr (b,.inl 0)
        | .incr b p => .inr (b,.inr (.inl p))
        | .work b p => .inr (b,.inr (.inr (.inl p)))
        | .trim b p => .inr (b,.inr (.inr (.inr p)))
        | .done b => .inr (b,.inl 1)
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite RecipePaleyRecordTM2.Phase := by
  let f : RecipePaleyRecordTM2.Phase → RecipePaleyPrepareTM2.Phase ⊕
      (Bool × (RecipeFactorRecordWriterTM2.Phase ⊕ Fin 5)) :=
    fun | .prepare p => .inl p | .write b p => .inr (b,.inl p)
        | .drain b i => .inr (b,.inr i)
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite RecipeRecordGroupTM2.Phase := by
  let f : RecipeRecordGroupTM2.Phase → (Fin 3 × RecipeFixedRecordTM2.Phase) ⊕
      ((Bool × RecipePaleyRecordTM2.Phase) ⊕ (Bool ⊕ Fin 2)) :=
    fun | .fixed i p => .inl (i,p) | .paley b p => .inr (.inl (b,p))
        | .finish b => .inr (.inr (.inl b)) | .increase => .inr (.inr (.inr 0))
        | .done => .inr (.inr (.inr 1))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite RecipeExchangeRecordTM2.Phase := by
  let f : RecipeExchangeRecordTM2.Phase → Bool × Fin 13 ×
      (Fin 13 ⊕ ((Fin 13 × RecipeRecordGroupTM2.Phase) ⊕ Unit)) :=
    fun | .ready b m n => (b,m,.inl n) | .group b m n p => (b,m,.inr (.inl (n,p)))
        | .after b m => (b,m,.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

namespace RecipeGreedySuffixRecordsTM2

instance : Finite Phase := by
  let f : Phase → RecipeExchangeRecordTM2.Phase ⊕ Fin 3 :=
    fun | .emit p => .inl p | .ready => .inr 0 | .advance => .inr 1 | .done => .inr 2
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.ready⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

noncomputable instance bankSymbols : ∀ k : Bank, Fintype (Alphabet k)
  | .inr _ => inferInstanceAs (Fintype (Fin 13))
  | .inl (.inr k) => RecipeFixedRecordTM2.bankSymbols k
  | .inl (.inl (.inr _)) => Fintype.ofFinite TensorStreamGenerator.Symbol
  | .inl (.inl (.inl (.inr _))) => inferInstanceAs (Fintype Bool)
  | .inl (.inl (.inl (.inl (.inl _)))) => inferInstanceAs (Fintype Unit)
  | .inl (.inl (.inl (.inl (.inr (.inl _))))) => inferInstanceAs (Fintype Bool)
  | .inl (.inl (.inl (.inl (.inr (.inr k))))) => RecipePowerTM2.bankSymbols k

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem owned_other (j : List Unit) (t : List Bool) (d : Digits) (p : Payload) (k : Bank)
    (hl : k≠level) (ht : k≠template) (ho : k≠out) (hd : k≠digits) :
    owned j t d p k=[] := by
  rcases k with (k|k)
  · rcases k with (k|k)
    · rcases k with (k|k)
      · rcases k with (k|k)
        · rcases k with (k|k)
          · cases k <;> first | contradiction | rfl
          · rcases k with (k|k)
            · cases k <;> first | contradiction | rfl
            · rfl
        · rfl
      · cases k; contradiction
    · rfl
  · cases k; contradiction

theorem initial_bound (j : List Unit) (t : List Bool) (d : Digits) (p : Payload) (v : Register) :
    CountedStackCompiler.Bounded (initial j t d p v).stk (j.length+t.length+d.length+p.length) := by
  intro k
  by_cases hl : k=level
  · subst k;change j.length≤_;omega
  by_cases ht : k=template
  · subst k;change t.length≤_;omega
  by_cases ho : k=out
  · subst k;change p.length≤_;omega
  by_cases hd : k=digits
  · subst k;change d.length≤_;omega
  change (owned j t d p k).length≤_
  rw [owned_other j t d p k hl ht ho hd]
  exact Nat.zero_le _

private theorem paley_mono (w : ℕ) {j L : ℕ} (h : j≤L) :
    RecipePaleyRecordTM2.price j w≤RecipePaleyRecordTM2.price L w := by
  unfold RecipePaleyRecordTM2.price RecipePaleyPrepareTM2.price RecipeRaisedPowerPrefixTM2.price
    RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
  gcongr

private theorem base_mono (w : ℕ) {j L : ℕ} (h : j≤L) :
    RecipeRecordGroupTM2.basePrice w j≤RecipeRecordGroupTM2.basePrice w L := by
  unfold RecipeRecordGroupTM2.basePrice
  gcongr
  exact paley_mono w (by omega)
private theorem raised_mono (w : ℕ) {j L : ℕ} (h : j≤L) :
    RecipeRecordGroupTM2.raisedPrice w j≤RecipeRecordGroupTM2.raisedPrice w L := by
  unfold RecipeRecordGroupTM2.raisedPrice
  gcongr
  exact paley_mono w h

def layerBound (w L : ℕ) := 12*(RecipeRecordGroupTM2.basePrice w L+
    RecipeRecordGroupTM2.raisedPrice w L+2)+6

theorem exchange_bound (w : ℕ) {j L : ℕ} (h : j≤L) (m : Fin 13) :
    2+RecipeExchangeRecordTM2.price w j m≤layerBound w L := by
  let a := RecipeRecordGroupTM2.basePrice w j
  let b := RecipeRecordGroupTM2.raisedPrice w j
  have ha := base_mono w h
  have hb := raised_mono w h
  have hm : m.val≤12 := by omega
  have H₁ := Nat.mul_le_mul (Nat.sub_le 12 m.val) (Nat.add_le_add_right ha 1)
  have H₂ := Nat.mul_le_mul hm (Nat.add_le_add_right hb 1)
  simp only [RecipeExchangeRecordTM2.price,RecipeExchangeRecordTM2.repeatPrice,
    RecipeExchangeRecordTM2.groupPrice,Bool.false_eq_true,ite_false,ite_true]
  unfold layerBound
  calc _ ≤ 12*(RecipeRecordGroupTM2.basePrice w L+1)+12*(RecipeRecordGroupTM2.raisedPrice w L+1)+6 := by omega
       _ = _ := by ring

theorem price_bound (w L j : ℕ) (ds : Digits) (h : j+ds.length≤L) :
    price w j ds≤ds.length*layerBound w L+2 := by
  induction ds generalizing j with
  | nil => simp [price]
  | cons m ds ih =>
    have hj : j≤L := by rw [List.length_cons] at h;omega
    have hd : j+1+ds.length≤L := by rw [List.length_cons] at h;omega
    have hx := exchange_bound w hj m
    have hp := ih (j+1) hd
    simp only [price,List.length_cons,Nat.succ_mul]
    omega

open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem encoded_suffix_one_tape (L R j : ℕ) (t : List Bool) (ht : t.length=W L R+1)
    (ds : Digits) (h : j+ds.length≤L) (tail : Payload) (v : Register)
    (x : TapeCfg Alphabet Phase Register) (hx : TrCfg (initial (List.replicate j ()) t ds tail v) x) :
    let w := W L R
    let T := ds.length*layerBound w L+2
    let N := j+t.length+ds.length+tail.length
    ∃ y : TapeCfg Alphabet Phase Register,∃ k≤T*(1+14*(2*(N+14*T)+3)),∃ r,
      TrCfg ⟨none,r,owned (List.replicate (j+ds.length) ()) t []
        (TensorStreamGenerator.input w (RecipeGreedyTraceMachine.expand j ds)++tail)⟩ y ∧
      Ticks (TM1.step (tr machine)) k x y := by
  intro w T N
  obtain ⟨k,hk,r,hK⟩ := encoded_suffix L R j t ht ds h tail v
  have hb : k≤T := hk.trans (price_bound w L j ds h)
  have hN : CountedStackCompiler.Bounded (initial (List.replicate j ()) t ds tail v).stk N := by
    simpa only [N,List.length_replicate] using initial_bound (List.replicate j ()) t ds tail v
  obtain ⟨y,l,hl,hy,hY⟩ := CountedStackCompiler.translate_run machine hK hx N 14 hN stack_calls
  refine ⟨y,l,hl.trans ?_,r,hy,hY⟩
  exact Nat.mul_le_mul hb (by omega)

end RecipeGreedySuffixRecordsTM2
end Patience.Orders.Query
