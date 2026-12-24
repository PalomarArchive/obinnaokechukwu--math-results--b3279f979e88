module
public import Patience.OrdersRectangleFrontTM2
public import Patience.OrdersSpanTM2
public import Patience.OrdersRectangleFallbackTM2
public import Patience.OrdersStackActiveLinker
public import Patience.OrdersRectangleRawSimpleMachine

/-! Raw rectangle prefix on one standard set of physical owners.
Only a finite bank selector changes at handoffs; neither original
dimension word nor any index, quantum, or rank is copied. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleRawSimpleTM2
open Turing Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler

abbrev F := RectangleFrontTM2.Phase
abbrev S := SpanTM2.Phase
abbrev K := RectangleFallbackTM2.Phase
abbrev Register := RectangleFrontTM2.Register

abbrev Bank := RectangleFrontTM2.Bank ⊕ (SpanTM2.Bank ⊕ RectangleFallbackTM2.Bank)
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool

inductive Phase
  | front (p : F)
  | span (selected : Bool) (p : S)
  | fallback (p : K)
  | large (selected : Bool)
  | bad
instance : Finite Phase := by
  let f : Phase → F ⊕ ((Bool × S) ⊕ (K ⊕ (Bool ⊕ Unit)))
    | .front p => .inl p
    | .span b p => .inr (.inl (b,p))
    | .fallback p => .inr (.inr (.inl p))
    | .large b => .inr (.inr (.inr (.inl b)))
    | .bad => .inr (.inr (.inr (.inr ())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.front (.choose,.left false)⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def frontLayout : Layout RectangleFrontTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl Bool⟩

/-- The Span size view names exactly the selected existing dimension. -/
def spanSlot (b : Bool) : SpanTM2.Bank → Bank
  | .size => .inl (RectangleFrontTM2.selected b)
  | .rank => .inl .rank
  | k => .inr (.inl k)

def spanLayout (b : Bool) : Layout SpanTM2.Alphabet Alphabet :=
  ⟨⟨spanSlot b,by
    intro x y h
    cases b <;> cases x <;> cases y <;> simp_all [spanSlot,RectangleFrontTM2.selected]⟩,
    fun _ => Equiv.refl Bool⟩

def fallbackSlot : RectangleFallbackTM2.Bank → Bank
  | .row => .inl .rowIndex
  | .column => .inl .columnIndex
  | .quantum => .inl .quantum
  | k => .inr (.inr k)

def fallbackLayout : Layout RectangleFallbackTM2.Alphabet Alphabet :=
  ⟨⟨fallbackSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .front p => match p.1 with
    | .done b i j =>
      .goto (fun _ => if i then if j then .span b (.packet0 ⟨.left,true⟩)
        else .fallback (.start .value) else .fallback (.start .zero))
    | _ => relocate frontLayout Phase.front (fun _ => .bad) (RectangleFrontTM2.machine p)
  | .span b (.done large) => .goto (fun _ => if large then .large b else .fallback (.start .identity))
  | .span b p => relocate (spanLayout b) (Phase.span b) (fun _ => .bad) (SpanTM2.machine p)
  | .fallback p => relocate fallbackLayout Phase.fallback (fun _ => .bad) (RectangleFallbackTM2.machine p)
  | .large _ | .bad => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | front p =>
    rcases p with ⟨f,c⟩
    cases f <;> first | (simp only [machine,relocate_calls]; exact RectangleFrontTM2.stack_calls _) | exact Nat.zero_le _
  | span b p =>
    cases p <;> first | (simp only [machine,relocate_calls]; exact SpanTM2.stack_calls _) | exact Nat.zero_le _
  | fallback p => simp only [machine,relocate_calls]; exact RectangleFallbackTM2.stack_calls _
  | large _ | bad => exact Nat.zero_le _

private theorem front_code (p : F) (v : Register) (s : RectangleFrontTM2.Stacks)
    (u : RectangleFrontTM2.Cfg) (h : TM2.step RectangleFrontTM2.machine ⟨some p,v,s⟩=some u)
    (hu : u.l≠none) :
    machine (.front p)=relocate frontLayout Phase.front (fun _ => .bad) (RectangleFrontTM2.machine p) := by
  rcases p with ⟨p,c⟩
  cases p <;> try rfl
  rename_i sel i j
  have h0 : TM2.step RectangleFrontTM2.machine ⟨some (RectangleFrontMachine.Phase.done sel i j,c),v,s⟩ =
      some ⟨none,v,s⟩ := rfl
  rw [h0] at h
  cases h
  exact False.elim (hu rfl)

private theorem span_code (b : Bool) (p : S) (v : Register) (s : SpanTM2.Stacks)
    (u : SpanTM2.Cfg) (h : TM2.step SpanTM2.machine ⟨some p,v,s⟩=some u)
    (hu : u.l≠none) :
    machine (.span b p)=relocate (spanLayout b) (Phase.span b) (fun _ => .bad) (SpanTM2.machine p) := by
  cases p <;> try rfl
  rename_i large
  have h0 : TM2.step SpanTM2.machine ⟨some (SpanTM2.Phase.done large),v,s⟩=some ⟨none,v,s⟩ := rfl
  rw [h0] at h
  cases h
  exact False.elim (hu rfl)

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hc : ∀ p v s u, TM2.step child ⟨some p,v,s⟩=some u → u.l≠none →
      machine (tag p)=relocate e tag (fun _ => .bad) (child p))
    {p p' : L} {v v' : Register} {s s' : Stacks} {n : ℕ}
    (h : Ticks (TM2.step child) n ⟨some p,v,project e s⟩ ⟨some p',v',project e s'⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → s' j=s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,s⟩ ⟨some (tag p'),v',s'⟩ := by
  obtain ⟨d,hd,hRel,hFrame⟩ := relocate_active e tag (fun _ => .bad) child machine hc h
    (by simp) (b := ⟨some (tag p),v,s⟩) ⟨rfl,rfl,rfl⟩
  obtain ⟨hLabel,hVar,hProj⟩ := hRel
  have hS : d.stk=s' := by
    funext j
    by_cases hm : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hm
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hProj k)
    · have hn : ∀ k, j≠e.slot k := fun k hk => hm ⟨k,hk⟩
      exact (hFrame _ hn).trans (hf _ hn).symm
  have hd' : d=⟨some (tag p'),v',s'⟩ := by
    rcases d with ⟨l,r,t⟩
    simp only [Label] at hLabel
    congr
  rwa [hd'] at hd

/-- Exact shared stack state. The unused Span size/rank slots are
empty, never another owner; their real views point into the front. -/
def owned (m n rank q i j : List Bool) (s : SpanTM2.Values) (out : List Bool) : Stacks
  | .inl b => RectangleFrontTM2.owned m n rank q i j b
  | .inr (.inl .size) | .inr (.inl .rank) => []
  | .inr (.inl b) => SpanTM2.owned s b
  | .inr (.inr .output) => out
  | .inr (.inr _) => []


/-- The real standard front lifted to the raw shared bank array. -/
theorem front_round {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (rank q : List Bool) (v : Register)
    (s : SpanTM2.Values) (out : List Bool) :
    let banks := owned (bits w m) (bits w n) rank q (bits w i) (bits w j) s out
    ∃ k≤24*w+12, Ticks (TM2.step machine) k
      ⟨some (.front (.choose,.left false)),v,banks⟩
      ⟨some (.front (.done (decide (n≤m)) (decide (i<min m n)) (decide (j<min m n)),.left false)),
        some (decide (min m n≤j)),banks⟩ := by
  obtain ⟨k,hk,h⟩ := RectangleFrontTM2.physical_front hm hn hi hj rank q v
  refine ⟨k,hk,?_⟩
  apply linked_exact frontLayout Phase.front RectangleFrontTM2.machine front_code
  · convert h using 1 <;> (congr 1; funext k; simp [project,frontLayout,owned])
  · intro _ _
    rfl

def blank : SpanTM2.Values := {}

def spanValues (w N rank : ℕ) : SpanTM2.Values :=
  let L := w+5
  let d := N-rank
  let T := d+1
  let trial := if N<rank then N else d
  {trial := bits L trial,difference := bits L d,one := bits L 1,span := bits L T,cutoff := bits L 23}

/-- Lifting the source span does not move selected size or rank. The
physical owner selected by the front is used in the injected layout. -/
theorem span_round {w m n rank : ℕ} (hm : m<2^w) (hn : n<2^w) (hr : rank<2^w)
    (b : Bool) (q i j out : List Bool) (v : Register) :
    let N := if b then n else m
    ∃ k≤69*w+341, Ticks (TM2.step machine) k
      ⟨some (.span b (.packet0 ⟨.left,true⟩)),v,
        owned (bits w m) (bits w n) (bits w rank) q i j blank out⟩
      ⟨some (.span b (.done (decide (23≤N-rank+1)))),some (decide (23≤N-rank+1)),
        owned (bits w m) (bits w n) (bits w rank) q i j (spanValues w N rank) out⟩ := by
  let N := if b then n else m
  have hN : N<2^w := by cases b <;> assumption
  obtain ⟨k,hk,h⟩ := SpanTM2.physical_span hN hr v
  refine ⟨k,hk,?_⟩
  apply linked_exact (spanLayout b) (Phase.span b) SpanTM2.machine (span_code b)
  · convert h using 1 <;> (congr 1; funext k; cases b <;> cases k <;>
      simp [project,spanLayout,spanSlot,owned,RectangleFrontTM2.selected,RectangleFrontTM2.owned,
        SpanTM2.owned,blank,spanValues,N])
  · intro j hj
    rcases j with p | (p | p)
    · rfl
    · cases p <;> first | rfl | (exfalso; exact hj .trial rfl) |
        (exfalso; exact hj .difference rfl) | (exfalso; exact hj .one rfl) |
        (exfalso; exact hj .span rfl) | (exfalso; exact hj .cutoff rfl)
    · cases p <;> rfl

/-- The source simple branch uses the original coordinate and quantum
owners. The only new word is the masked output, if required. -/
theorem fallback_round {w i j : ℕ} (hi : i<2^w) (hj : j<2^w)
    (m : RectangleFallbackTM2.Mode) (q : ℕ) (v : Register)
    (rows cols rank : List Bool) (s : SpanTM2.Values) :
    ∃ k≤23*w+13, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.fallback (.start m)),v,
        owned rows cols rank (bits w q) (bits w i) (bits w j) s []⟩
      ⟨some (.fallback (.done (RectangleFallbackTM2.useQuantum m))),r,
        owned rows cols rank (bits w q) (bits w i) (bits w j) s
          (RectangleFallbackTM2.finishWord m w i j q)⟩ := by
  obtain ⟨k,hk,r,h,_⟩ := RectangleFallbackTM2.physical_fallback hi hj m q v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact fallbackLayout Phase.fallback RectangleFallbackTM2.machine (fun _ _ _ _ _ _ => rfl)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,fallbackLayout,fallbackSlot,owned,RectangleFrontTM2.owned,RectangleFallbackTM2.owned])
  · intro j hj
    rcases j with p | (p | p)
    · rfl
    · cases p <;> rfl
    · cases p <;> first | rfl | (exfalso; exact hj .output rfl)


def rawOwned (w m n rank q i j : ℕ) (s : SpanTM2.Values) (out : List Bool) : Stacks :=
  owned (bits w m) (bits w n) (bits w rank) (bits w q) (bits w i) (bits w j) s out

def rawInput (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  ⟨some (.front (.choose,.left false)),v,rawOwned w m n rank q i j blank []⟩

/-- Both in-range indices enter the physical span on the original
selected dimension owner, and retain source span data. -/
theorem raw_inside_span {w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (q : ℕ) (v : Register) :
    let N := min m n
    let b := decide (n≤m)
    let T := N-rank+1
    ∃ k≤93*w+354, Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
      ⟨some (.span b (.done (decide (23≤T)))),some (decide (23≤T)),
        rawOwned w m n rank q i j (spanValues w N rank) []⟩ := by
  dsimp only
  let b := decide (n≤m)
  let N := min m n
  let s := rawOwned w m n rank q i j blank []
  have hN : N<2^w := (min_le_left ..).trans_lt hm
  have hsel : (if b then n else m)=N := by
    simpa only [conditional_spec hm hn] using RectangleRawSimpleMachine.select_min w m n hm hn
  obtain ⟨k,hk',p⟩ := front_round hm hn (hi.trans hN) (hj.trans hN)
    (bits w rank) (bits w q) v blank []
  have p0 : Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
      ⟨some (.front (.done b true true,.left false)),some (decide (N≤j)),s⟩ := by
    simpa [rawInput,rawOwned,b,N,s,hi,hj] using p
  have dispatch : Ticks (TM2.step machine) 1
      ⟨some (.front (.done b true true,.left false)),some (decide (N≤j)),s⟩
      ⟨some (.span b (.packet0 ⟨.left,true⟩)),some (decide (N≤j)),s⟩ := ticks_one rfl
  obtain ⟨l,hl,hSpan⟩ := span_round hm hn hk b (bits w q) (bits w i) (bits w j) []
    (some (decide (N≤j)))
  rw [hsel] at hSpan
  exact ⟨k+1+l,by omega,ticks_join (ticks_join p0 dispatch) hSpan⟩

/-- Actual large raw prefix; this is the source boundary for later
selected-order work, not a claim about executing that later work. -/
theorem raw_large_boundary {w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let b := decide (n≤m)
    ∃ k≤93*w+355, Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
      ⟨some (.large b),some true,rawOwned w m n rank q i j (spanValues w (min m n) rank) []⟩ := by
  obtain ⟨k,hk',h⟩ := raw_inside_span hm hn hk hi hj q v
  simp only [hL,decide_true] at h
  exact ⟨k+1,by omega,ticks_join h (ticks_one rfl)⟩

/-- Literal outside branch with no span computation; the original
quantum remains the value-branch output owner. -/
theorem raw_outside_boundary {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (hout : (¬ i < min m n) ∨ (¬ j < min m n))
    (rank q : ℕ) (v : Register) :
    ∃ mode, RectangleFallbackMachine.branch (decide (i<min m n))
      (decide (j<min m n)) (decide (23≤min m n-rank+1))=some mode ∧
      ∃ k≤24*w+13, ∃ r, Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
        ⟨some (.fallback (.start mode)),r,rawOwned w m n rank q i j blank []⟩ := by
  obtain ⟨k,hk,p⟩ := front_round hm hn hi hj (bits w rank) (bits w q) v blank []
  by_cases hI : i<min m n
  · have hJ := hout.resolve_left (fun h => h hI)
    refine ⟨.value,by simp [RectangleFallbackMachine.branch,hI,hJ],k+1,by omega,some (decide (min m n≤j)),?_⟩
    simp only [hI,hJ,decide_true,decide_false] at p
    exact ticks_join p (ticks_one rfl)
  · refine ⟨.zero,by simp [RectangleFallbackMachine.branch,hI],k+1,by omega,some (decide (min m n≤j)),?_⟩
    simp only [hI,decide_false] at p
    exact ticks_join p (ticks_one rfl)

/-- The inside/small branch reaches identity evaluation only after
the actual source span computation has selected not-large. -/
theorem raw_small_boundary {w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : ¬ (23≤min m n-rank+1))
    (q : ℕ) (v : Register) :
    ∃ k≤93*w+355, Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
      ⟨some (.fallback (.start .identity)),some false,
        rawOwned w m n rank q i j (spanValues w (min m n) rank) []⟩ := by
  obtain ⟨k,hk',h⟩ := raw_inside_span hm hn hk hi hj q v
  simp only [hL,decide_false] at h
  exact ⟨k+1,by omega,ticks_join h (ticks_one rfl)⟩

def selectedOutputBank (mode : RectangleFallbackTM2.Mode) : Bank :=
  fallbackSlot (RectangleFallbackTM2.outputBank (RectangleFallbackTM2.useQuantum mode))

private theorem payoff_word_eq {w A m n rank q i j : ℕ} {mode : RectangleFallbackTM2.Mode}
    (h : RectangleFallbackMachine.branch (decide (i<min m n)) (decide (j<min m n))
      (decide (23≤min m n-rank+1))=some mode) :
    RectangleFallbackTM2.payoffWord mode w i j q=bits w (rectPayoff A m n rank q i j) := by
  by_cases hI : i<min m n
  · by_cases hJ : j<min m n
    · by_cases hL : 23≤min m n-rank+1
      · simp [RectangleFallbackMachine.branch,hI,hJ,hL] at h
      · have he : mode=.identity := by simpa [RectangleFallbackMachine.branch,hI,hJ,hL,eq_comm] using h
        subst mode
        simp only [RectangleFallbackTM2.payoffWord,rectPayoff,hI,hJ,ite_true,
          small_square A (min m n) rank q i j (by omega)]
    · have he : mode=.value := by simpa [RectangleFallbackMachine.branch,hI,hJ,eq_comm] using h
      subst mode
      simp [RectangleFallbackTM2.payoffWord,rectPayoff,hI,hJ]
  · have he : mode=.zero := by simpa [RectangleFallbackMachine.branch,hI,eq_comm] using h
    subst mode
    simp [RectangleFallbackTM2.payoffWord,rectPayoff,hI]

/-- The complete actual raw simple payoff branch in standard TM2.
The answer owner is selected in finite control; no output word copy. -/
theorem raw_simple_payoff {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) (v : Register) :
    ∃ mode, RectangleFallbackMachine.branch (decide (i<min m n)) (decide (j<min m n))
      (decide (23≤min m n-rank+1))=some mode ∧
      ∃ k≤116*w+368, ∃ r,
        let data := if i<min m n ∧ j<min m n then spanValues w (min m n) rank else blank
        let banks := rawOwned w m n rank q i j data (RectangleFallbackTM2.finishWord mode w i j q)
        Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
          ⟨some (.fallback (.done (RectangleFallbackTM2.useQuantum mode))),r,banks⟩ ∧
        banks (selectedOutputBank mode)=bits w (rectPayoff A m n rank q i j) := by
  let data := if i<min m n ∧ j<min m n then spanValues w (min m n) rank else blank
  have hOut (mode : RectangleFallbackTM2.Mode) :
      rawOwned w m n rank q i j data (RectangleFallbackTM2.finishWord mode w i j q)
        (selectedOutputBank mode)=RectangleFallbackTM2.payoffWord mode w i j q := by
    cases mode <;> rfl
  have hStart : ∃ mode,
      RectangleFallbackMachine.branch (decide (i<min m n)) (decide (j<min m n))
        (decide (23≤min m n-rank+1))=some mode ∧
      ∃ k≤93*w+355, ∃ r, Ticks (TM2.step machine) k (rawInput w m n rank q i j v)
        ⟨some (.fallback (.start mode)),r,rawOwned w m n rank q i j data []⟩ := by
    by_cases hout : (¬ i < min m n) ∨ (¬ j < min m n)
    · obtain ⟨mode,he,k,hk',r,h⟩ := raw_outside_boundary hm hn hi hj hout rank q v
      have hd : ¬ (i<min m n ∧ j<min m n) := by tauto
      exact ⟨mode,he,k,by omega,r,by simpa only [data,ite_eq_right hd] using h⟩
    · have hI : i<min m n := by omega
      have hJ : j<min m n := by omega
      have hL : ¬ (23≤min m n-rank+1) := by omega
      obtain ⟨k,hk',h⟩ := raw_small_boundary hm hn hk hI hJ hL q v
      refine ⟨.identity,by simp [RectangleFallbackMachine.branch,hI,hJ,hL],k,hk',some false,?_⟩
      simpa [data,hI,hJ] using h
  obtain ⟨mode,hMode,k,hk',r,h⟩ := hStart
  obtain ⟨l,hl,r',hPay⟩ := fallback_round hi hj mode q r (bits w m) (bits w n) (bits w rank) data
  exact ⟨mode,hMode,k+l,by omega,r',ticks_join h hPay,(hOut mode).trans (payoff_word_eq hMode)⟩


theorem rawInput_bound (w m n rank q i j : ℕ) (v : Register) :
    Bounded (rawInput w m n rank q i j v).stk w := by
  intro k
  rcases k with a | (a | a)
  · cases a <;> simp [rawInput,rawOwned,owned,RectangleFrontTM2.owned,bits_length]
  · cases a <;> simp [rawInput,rawOwned,owned,SpanTM2.owned,blank]
  · cases a <;> simp [rawInput,rawOwned,owned]

open Turing.TM2to1 CountedTapeShuttle

def tapePolynomial (T w : ℕ) : ℕ := T*(1+(2*(w+T)+3))

/-- Actual standard TM1 simulation through the terminal simple payoff
boundary on a properly encoded raw six-owner input. -/
theorem raw_simple_payoff_one_tape {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) (v : Register)
    (x : TapeCfg Alphabet Phase Register) (hx : TrCfg (rawInput w m n rank q i j v) x) :
    ∃ mode, RectangleFallbackMachine.branch (decide (i<min m n)) (decide (j<min m n))
      (decide (23≤min m n-rank+1))=some mode ∧
      ∃ y : TapeCfg Alphabet Phase Register, ∃ ticks≤tapePolynomial (116*w+368) w, ∃ r,
        let data := if i<min m n ∧ j<min m n then spanValues w (min m n) rank else blank
        let banks := rawOwned w m n rank q i j data (RectangleFallbackTM2.finishWord mode w i j q)
        TrCfg ⟨some (.fallback (.done (RectangleFallbackTM2.useQuantum mode))),r,banks⟩ y ∧
        Ticks (TM1.step (tr machine)) ticks x y ∧
        banks (selectedOutputBank mode)=bits w (rectPayoff A m n rank q i j) := by
  obtain ⟨mode,hM,k,hk',r,h,hOut⟩ := raw_simple_payoff (A:=A) hm hn hk hi hj hs v
  obtain ⟨y,t,ht,hy,hR⟩ := translate_run machine h hx w 1
    (rawInput_bound w m n rank q i j v) stack_calls
  refine ⟨mode,hM,y,t,ht.trans ?_,r,hy,hR,hOut⟩
  simp only [tapePolynomial,one_mul,mul_one]
  exact Nat.mul_le_mul hk' (by omega)

/-- Genuine one-tape large prefix under the same physical ABI; the next
source operation can use the large boundary's selected-order input. -/
theorem raw_large_boundary_one_tape {w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) (x : TapeCfg Alphabet Phase Register)
    (hx : TrCfg (rawInput w m n rank q i j v) x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ ticks≤tapePolynomial (93*w+355) w,
      TrCfg ⟨some (.large (decide (n≤m))),some true,
        rawOwned w m n rank q i j (spanValues w (min m n) rank) []⟩ y ∧
      Ticks (TM1.step (tr machine)) ticks x y := by
  obtain ⟨k,hk',h⟩ := raw_large_boundary hm hn hk hi hj hL q v
  obtain ⟨y,t,ht,hy,hR⟩ := translate_run machine h hx w 1
    (rawInput_bound w m n rank q i j v) stack_calls
  refine ⟨y,t,ht.trans ?_,hy,hR⟩
  simp only [tapePolynomial,one_mul,mul_one]
  exact Nat.mul_le_mul hk' (by omega)

end Patience.Orders.Query.RectangleRawSimpleTM2
