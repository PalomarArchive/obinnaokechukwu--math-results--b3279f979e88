module
public import Patience.OrdersChosenOrderBuildLevelsTM2
public import Patience.OrdersStockInputFrameTM2

/-! # Standard packed cap to the literal full stock input
The selected level word and normalized cap from the original source
prefix are redirected to their physical existing owners, not copied. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderStockFrameTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := ChosenOrderBuildLevelsTM2.Bank
abbrev Child := StockInputFrameTM2.Bank
abbrev Bank := Prev ⊕ Child
abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderBuildLevelsTM2.Alphabet k
  | .inr k => StockInputFrameTM2.Alphabet k

abbrev Register := ChosenOrderBuildLevelsTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | prev (q : ChosenOrderBuildLevelsTM2.Phase)
  | child (q : StockInputFrameTM2.Phase)
  | done

instance : Inhabited Phase := ⟨.prev default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def levelKey : Prev := .inr (.inr (.inr .out))
def capKey : Prev := .inl ChosenOrderBuildLevelsTM2.capKey

def home (k : Child) : Σ j : Bank, StockInputFrameTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .decode .original => ⟨.inl levelKey,Equiv.refl Bool⟩
  | .frame .src => ⟨.inl capKey,Equiv.refl Bool⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (k : Child) : Bank := (home k).1
theorem slots_injective : Injective slot := by
  rintro (x|x|x) (y|y|y) h <;> cases x <;> cases y <;> first | rfl | cases h

def prevLayout : Layout ChosenOrderBuildLevelsTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def childLayout : Layout StockInputFrameTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def machine (A : ℕ) : Phase → Stmt
  | .prev q => relocate prevLayout Phase.prev (fun _ => .child (.decode (.wire .read)))
      (ChosenOrderBuildLevelsTM2.machine A q)
  | .child q => relocate childLayout Phase.child (fun _ => .done) (StockInputFrameTM2.machine q)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init (.inl (.inl (.inl (.inl (.inl .original))))) bs

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | prev q => rw [machine,relocate_calls]; exact ChosenOrderBuildLevelsTM2.stack_calls A q
  | child q =>
    rw [machine,relocate_calls]
    exact (StockInputFrameTM2.stack_calls q).trans (by omega)
  | done => exact Nat.zero_le _

private theorem prevView (s : Stacks) (k : Prev) : project prevLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem child_prepared (s : Stacks) (lv cap : List Bool) (v : Register)
    (hl : s (.inl levelKey)=lv) (hr : s (.inl capKey)=cap)
    (hf : ∀ k, s (.inr k)=[]) :
    project childLayout s=(StockInputFrameTM2.initial lv cap v).stk := by
  funext k
  cases k with
  | decode k =>
    cases k with
    | original => change List.map id (s (.inl levelKey))=lv; rw [List.map_id_fun]; exact hl
    | _ => change List.map _ (s (.inr _))=[]; rw [hf];rfl
  | frame k =>
    cases k with
    | src => change List.map id (s (.inl capKey))=cap; rw [List.map_id_fun]; exact hr
    | _ => change List.map _ (s (.inr _))=[]; rw [hf];rfl
  | padding k => cases k <;> (change List.map _ (s (.inr _))=[]; rw [hf];rfl)

def ownedLevel (s : Stacks) (a : Bool) : List Unit :=
  if a then s (.inr (.decode .a1)) else s (.inr (.decode .a0))

def widthTicks (A w : ℕ) :=
  ChosenOrderBuildLevelsTM2.widthTicks A w+
    StockInputFrameTM2.price (initWidth A (w+1)) ((w+1)^(A+1)) (w+1)+1

theorem stock_price_mono {w L ell w' L' ell' : ℕ}
    (hw : w≤w') (hL : L≤L') (he : ell≤ell') :
    StockInputFrameTM2.price w L ell≤StockInputFrameTM2.price w' L' ell' := by
  unfold StockInputFrameTM2.price StockInputFrameTM2.widthBudget RecipeBinaryToUnaryMachine.price
    RecipeStockWidthPaddingMachine.price RecipeWorkspaceTapeMachine.price
  gcongr

theorem encoded_stock_frame {A w R : ℕ} (hR : R<2^w) :
    let L := lastLevel A R+1
    ∃ k≤widthTicks A w, ∃ s' : Stacks, ∃ a,
      Ticks (TM2.step (machine A)) k (input (bits w R)) ⟨none,some a,s'⟩ ∧
      ownedLevel s' a=List.replicate L () ∧
      s' (.inr (.frame .template))=List.replicate (W L R) false ∧
      s' (.inr (.frame .out))=bits (W L R) R := by
  intro L
  let ell := inputLength R
  let n := initWidth A ell
  have hn : (buildLevels A ell).1=L := (buildLevels_spec A ell (Nat.succ_pos _)).1
  obtain ⟨i,hi,s,v,hI,hL,hR'⟩ := ChosenOrderBuildLevelsTM2.encoded_buildLevels (A := A) hR
  have h0 : Related prevLayout Phase.prev (fun _ => .child (.decode (.wire .read)))
      (ChosenOrderBuildLevelsTM2.input (bits w R)) (input (bits w R)) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [prevView]
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        cases j with
        | inl j =>
          cases j with
          | inl j => cases j <;> rfl
          | inr j => cases j <;> rfl
        | inr j => cases j <;> rfl
      | inr j => cases j <;> rfl
    | inr j => rfl
  obtain ⟨t,hT,hP,hF⟩ := halt_to_next prevLayout Phase.prev (fun _ => .child (.decode (.wire .read)))
    (ChosenOrderBuildLevelsTM2.machine A) (machine A) (fun _ => rfl) hI h0
  have hl := congrFun hP levelKey
  have hr := congrFun hP capKey
  rw [prevView] at hl hr
  have hOut : t (.inl levelKey)=bits n L := hl.trans (by rw [←hn]; exact hL)
  have hCap : t (.inl capKey)=bits ell R := hr.trans hR'
  have hFresh (k : Child) : t (.inr k)=[] := hF _ (by intro j e; cases e)
  obtain ⟨_,_,hPow,_,_⟩ := RecipeLevelsMachine.work_width_fits A ell
  have hLL : L≤ell^(A+1) := levels_poly_bits A R
  obtain ⟨j,hj,a,f,hJ,hu,ht,hc⟩ := StockInputFrameTM2.encoded_frame (hLL.trans_lt hPow) R v
  have h1 : Related childLayout Phase.child (fun _ => .done)
      (StockInputFrameTM2.initial (bits n L) (bits ell R) v)
      (⟨some (.child (.decode (.wire .read))),v,t⟩ : Cfg) :=
    ⟨rfl,rfl,child_prepared _ _ _ _ hOut hCap hFresh⟩
  obtain ⟨z,hZ,hQ,_⟩ := halt_to_next childLayout Phase.child (fun _ => .done)
    StockInputFrameTM2.machine (machine A) (fun _ => rfl) hJ h1
  have stop : Ticks (TM2.step (machine A)) 1 ⟨some .done,some a,z⟩ ⟨none,some a,z⟩ := ticks_one rfl
  have hW : ell≤w+1 := by
    change Nat.log 2 R+1≤w+1
    by_cases hz : R=0
    · subst R; exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  have hJ' : j≤StockInputFrameTM2.price (initWidth A (w+1)) ((w+1)^(A+1)) (w+1) :=
    hj.trans (stock_price_mono (by unfold initWidth; gcongr)
      (hLL.trans (Nat.pow_le_pow_left hW _)) hW)
  have hLevel : ownedLevel z a=List.replicate L () := by
    cases a with
    | false =>
      have e := congrFun hQ (StockInputFrameTM2.Bank.decode .a0)
      change List.map id (z (.inr (.decode .a0)))=StockInputFrameTM2.levelOut f false at e
      rw [List.map_id_fun] at e
      exact e.trans hu
    | true =>
      have e := congrFun hQ (StockInputFrameTM2.Bank.decode .a1)
      change List.map id (z (.inr (.decode .a1)))=StockInputFrameTM2.levelOut f true at e
      rw [List.map_id_fun] at e
      exact e.trans hu
  have hTemplate := congrFun hQ (StockInputFrameTM2.Bank.frame .template)
  have hWide := congrFun hQ (StockInputFrameTM2.Bank.frame .out)
  change List.map id (z (.inr (.frame .template)))=_ at hTemplate
  change List.map id (z (.inr (.frame .out)))=_ at hWide
  rw [List.map_id_fun] at hTemplate hWide
  have hRun := ticks_join hT hZ
  exact ⟨i+j+1,Nat.add_le_add_right (Nat.add_le_add hi hJ') 1,z,a,ticks_join hRun stop,
    hLevel,hTemplate.trans ht,hWide.trans hc⟩

private instance : Finite RecipeBinaryToUnaryTM2.Phase := by
  let f : RecipeBinaryToUnaryTM2.Phase →
      SqrtSquareWireTM2.Phase ⊕ (RecipeUnaryDecodeTM2.Phase ⊕ Unit)
    | .wire q => .inl q
    | .count q => .inr (.inl q)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeStockWidthPaddingTM2.Phase := by
  let f : RecipeStockWidthPaddingTM2.Phase →
      Fin 7 × Option (RecipeStockWidthPaddingTM2.Mode × RecipeWorkspaceTM2.Phase) ×
        Option (Fin 6) × Option (Fin 97) × Option (Fin 9)
    | .seed => (0,none,none,none,none)
    | .work m q => (1,some (m,q),none,none,none)
    | .trimCopy n => (2,none,some n,none,none)
    | .trimSquare n => (3,none,some n,none,none)
    | .seedScale n => (4,none,none,some n,none)
    | .pad n => (5,none,none,none,some n)
    | .done => (6,none,none,none,none)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite StockInputFrameTM2.Phase := by
  let f : StockInputFrameTM2.Phase → RecipeBinaryToUnaryTM2.Phase ⊕
      ((Bool × RecipeStockWidthPaddingTM2.Phase) ⊕ ((Bool × StockWidthFrameTM2.Phase) ⊕ Bool))
    | .decode q => .inl q
    | .pad a q => .inr (.inl (a,q))
    | .frame a q => .inr (.inr (.inl (a,q)))
    | .done a => .inr (.inr (.inr a))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite Phase := by
  let f : Phase → ChosenOrderBuildLevelsTM2.Phase ⊕ (StockInputFrameTM2.Phase ⊕ Unit)
    | .prev p => .inl p
    | .child q => .inr (.inl q)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => ChosenOrderBuildLevelsTM2.bankSymbols k
  | .inr (.decode k) => RecipeBinaryToUnaryTM2.bankSymbols k
  | .inr (.padding _) => inferInstanceAs (Fintype Unit)
  | .inr (.frame k) => StockWidthFrameTM2.bankSymbols k

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

open CountedTapeShuttle
open Turing.TM2to1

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
  TM1.init (trInit (.inl (.inl (.inl (.inl (.inl .original))))) bs)

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) (.inl (.inl (.inl (.inl (.inl .original))))) bs

theorem input_bound (bs : List Bool) : CountedStackCompiler.Bounded (input bs).stk bs.length := by
  intro k
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k => cases k <;> first | exact le_rfl | exact Nat.zero_le _
          | inr k => cases k <;> exact Nat.zero_le _
        | inr k => cases k <;> exact Nat.zero_le _
      | inr k => cases k <;> exact Nat.zero_le _
    | inr k => exact Nat.zero_le _
  | inr k => exact Nat.zero_le _

def tapePolynomial (A w : ℕ) :=
  let T := widthTicks A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem encoded_stock_frame_one_tape {A w R : ℕ} (hR : R<2^w) :
    let L := lastLevel A R+1
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial A w, ∃ s' : Stacks, ∃ a,
      TrCfg ⟨none,some a,s'⟩ z ∧
      Ticks (TM1.step (tr (machine A))) t (tapeInput (bits w R)) z ∧
      ownedLevel s' a=List.replicate L () ∧
      s' (.inr (.frame .template))=List.replicate (W L R) false ∧
      s' (.inr (.frame .out))=bits (W L R) R := by
  intro L
  obtain ⟨n,hn,st,a,hN,hL,hF,hR'⟩ := encoded_stock_frame (A := A) hR
  have hb : CountedStackCompiler.Bounded (input (bits w R)).stk w := by
    simpa only [bits_length] using input_bound (bits w R)
  let B := max (A+1) 2
  obtain ⟨z,t,ht,hZ,hT⟩ := CountedStackCompiler.translate_run (machine A) hN
    (input_related (bits w R)) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B hn
  have ho : 2*(w+n*B)+3≤2*(w+widthTicks A w*B)+3 := by omega
  change ∃ z, ∃ t≤widthTicks A w*(1+B*(2*(w+widthTicks A w*B)+3)), ∃ s', _
  exact ⟨z,t,ht.trans (Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),
    st,a,hZ,hT,hL,hF,hR'⟩

end Patience.Orders.Query.ChosenOrderStockFrameTM2
