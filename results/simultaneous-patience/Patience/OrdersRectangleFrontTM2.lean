module
public import Patience.OrdersRectangleFrontMachine
public import Patience.OrdersPreservedCompareTM2
public import Patience.OrdersStackLinker

/-! Actual raw rectangle front using a shared, relocated standard
preserved comparison; the selected dimension is a bank name. -/

@[expose] public section
namespace Patience.Orders.Query.RectangleFrontTM2
open Turing Patience.Orders.Binary
open StackLinker ConditionalTM2 CountedStackCompiler

abbrev Front := RectangleFrontMachine.Phase
abbrev CP := PreservedCompareTM2.Phase
abbrev Phase := Front × CP
abbrev Register := PreservedCompareTM2.Register

inductive Bank
  | rows | columns | rank | quantum | rowIndex | columnIndex | savedL | savedR
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := Bank → List Bool

instance : Inhabited Phase := ⟨(.choose,.left false)⟩

def selected (b : Bool) : Bank := if b then .columns else .rows

def slot (p : Front) : PreservedCompareTM2.Bank → Bank
  | .left => match p with
    | .choose => .rows
    | .testRow _ => .rowIndex
    | .testCol .. => .columnIndex
    | .done .. => .rows
  | .right => match p with
    | .testRow c | .testCol c _ => selected c
    | _ => .columns
  | .saveL => .savedL
  | .saveR => .savedR

def layout (p : Front) : Layout PreservedCompareTM2.Alphabet Alphabet :=
  ⟨⟨slot p,by
      intro x y h
      cases p with
      | choose => cases x <;> cases y <;> simp_all [slot]
      | testRow c => cases c <;> cases x <;> cases y <;> simp_all [slot,selected]
      | testCol c i => cases c <;> cases x <;> cases y <;> simp_all [slot,selected]
      | done c i j => cases x <;> cases y <;> simp_all [slot]⟩,
    fun _ => Equiv.refl Bool⟩

def terminal : Front → Bool
  | .done .. => true
  | _ => false

def tag (p : Front) (c : CP) : Phase := ⟨p,c⟩
def next (p : Front) (v : Register) : Phase :=
  (RectangleFrontMachine.next p (v.getD false),.left false)

def machine (p : Phase) : Stmt :=
  if terminal p.1 then .halt
  else relocate (layout p.1) (tag p.1) (next p.1) (PreservedCompareTM2.machine p.2)

theorem stack_calls (p : Phase) : stackCalls (machine p) ≤ 1 := by
  unfold machine
  split
  · exact Nat.zero_le _
  · rw [relocate_calls]
    exact PreservedCompareTM2.stack_calls _

def owned (m n rank q i j : List Bool) : Stacks
  | .rows => m
  | .columns => n
  | .rank => rank
  | .quantum => q
  | .rowIndex => i
  | .columnIndex => j
  | .savedL | .savedR => []

private theorem project_slot (p : Front) (s : Stacks) (k : PreservedCompareTM2.Bank) :
    project (layout p) s k = s (slot p k) := by
  change (s (slot p k)).map id=s (slot p k)
  rw [List.map_id_fun]; rfl

private theorem reconcile (p : Front) (s t : Stacks)
    (h : project (layout p) t=project (layout p) s)
    (hf : ∀ j, (∀ k, j≠(layout p).slot k) → t j=s j) : t=s := by
  funext j
  by_cases hj : ∃ k : PreservedCompareTM2.Bank, j=slot p k
  · obtain ⟨k,rfl⟩ := hj
    exact (project_slot p t k).symm.trans ((congrFun h k).trans (project_slot p s k))
  · exact hf j (fun k hk => hj ⟨k,hk⟩)

/-- One real comparison consumes only its two selected banks and restores
them exactly; all other banks are framed. -/
theorem round (p : Front) (hp : terminal p=false) (w x y : ℕ) (v : Register) (s : Stacks)
    (hs : project (layout p) s =
      PreservedCompareTM2.bank (PreservedCompareMachine.start (bits w x) (bits w y))) :
    ∃ k≤8*w+4, Ticks (TM2.step machine) k
      ⟨some (tag p (.left false)),v,s⟩
      ⟨some (tag (RectangleFrontMachine.next p (conditional w x y).1.2) (.left false)),
        some (conditional w x y).1.2,s⟩ := by
  obtain ⟨k,hk,hRun⟩ := PreservedCompareTM2.encoded_compare w x y v
  have hCode : ∀ pc, machine (tag p pc) =
      relocate (layout p) (tag p) (next p) (PreservedCompareTM2.machine pc) := by
    intro pc
    simp [machine,tag,hp]
  have hRel : Related (layout p) (tag p) (next p)
      (PreservedCompareTM2.active (PreservedCompareMachine.start (bits w x) (bits w y)) v)
      ⟨some (tag p (.left false)),v,s⟩ := ⟨rfl,rfl,hs⟩
  obtain ⟨t,ht,hproj,hframe⟩ := halt_to_next (layout p) (tag p) (next p) _ machine hCode hRun hRel
  have hSame : project (layout p) t=project (layout p) s := hproj.trans hs.symm
  have htS := reconcile p s t hSame hframe
  subst t
  exact ⟨k,hk,ht⟩


private theorem choose_view (m n r q i j : List Bool) :
    project (layout .choose) (owned m n r q i j) =
      PreservedCompareTM2.bank (PreservedCompareMachine.start m n) := by
  funext k
  cases k <;> rw [project_slot] <;> rfl

private theorem row_view (b : Bool) (m n r q i j : List Bool) :
    project (layout (.testRow b)) (owned m n r q i j) =
      PreservedCompareTM2.bank (PreservedCompareMachine.start i (if b then n else m)) := by
  funext k
  cases b <;> cases k <;> rw [project_slot] <;> rfl

private theorem col_view (b a : Bool) (m n r q i j : List Bool) :
    project (layout (.testCol b a)) (owned m n r q i j) =
      PreservedCompareTM2.bank (PreservedCompareMachine.start j (if b then n else m)) := by
  funext k
  cases b <;> cases k <;> rw [project_slot] <;> rfl

/-- The actual three raw front comparisons in one standard TM2, at
the source's conditional values, with no word copies or bank resets. -/
theorem actual_front (w m n i j : ℕ) (rank q : List Bool) (v : Register) :
    let b := (conditional w m n).1.2
    let N := if b then n else m
    let a := !(conditional w i N).1.2
    let c := !(conditional w j N).1.2
    let s := owned (bits w m) (bits w n) rank q (bits w i) (bits w j)
    ∃ k≤24*w+12, Ticks (TM2.step machine) k
      ⟨some (.choose,.left false),v,s⟩
      ⟨some (.done b a c,.left false),some (conditional w j N).1.2,s⟩ := by
  dsimp only
  let b := (conditional w m n).1.2
  let N := if b then n else m
  let a := !(conditional w i N).1.2
  let s := owned (bits w m) (bits w n) rank q (bits w i) (bits w j)
  obtain ⟨k,hk,h1⟩ := round .choose rfl w m n v s
    (choose_view _ _ _ _ _ _)
  have hr : project (layout (.testRow b)) s =
      PreservedCompareTM2.bank (PreservedCompareMachine.start (bits w i) (bits w N)) := by
    rw [row_view]
    cases hb : b <;> simp [N,hb]
  obtain ⟨l,hl,h2⟩ := round (.testRow b) rfl w i N (some b) s hr
  have hc : project (layout (.testCol b a)) s =
      PreservedCompareTM2.bank (PreservedCompareMachine.start (bits w j) (bits w N)) := by
    rw [col_view]
    cases hb : b <;> simp [N,hb]
  obtain ⟨t,ht,h3⟩ := round (.testCol b a) rfl w j N (some (conditional w i N).1.2) s hc
  exact ⟨k+l+t,by omega,ticks_join (ticks_join h1 h2) h3⟩

/-- Source-exact min and range checks, preserving all six owners,
with the real bank selector kept in finite control. -/
theorem physical_front {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (rank q : List Bool) (v : Register) :
    let s := owned (bits w m) (bits w n) rank q (bits w i) (bits w j)
    ∃ k≤24*w+12, Ticks (TM2.step machine) k
      ⟨some (.choose,.left false),v,s⟩
      ⟨some (.done (decide (n≤m)) (decide (i<min m n)) (decide (j<min m n)),.left false),
        some (decide (min m n≤j)),s⟩ := by
  have hmin : min m n<2^w := (min_le_left ..).trans_lt hm
  have hsel : (if decide (n≤m) then n else m)=min m n := by
    by_cases h : n≤m
    · simp [h]
    · have h' : m≤n := le_of_lt (not_le.mp h)
      simp [h,min_eq_left h']
  obtain ⟨k,hk,hRun⟩ := actual_front w m n i j rank q v
  rw [conditional_spec hm hn] at hRun
  rw [hsel,conditional_spec hi hmin,conditional_spec hj hmin] at hRun
  have hflip (x : ℕ) : (!decide (min m n≤x))=decide (x<min m n) := by
    by_cases h : min m n≤x
    · simp [h,not_lt_of_ge h]
    · simp [h,not_le.mp h]
  rw [hflip i,hflip j] at hRun
  exact ⟨k,hk,hRun⟩


/-- Standalone front additionally halts after one literal instruction.
The dispatch phase itself remains available in physical_front for linking. -/
theorem physical_front_halt {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (rank q : List Bool) (v : Register) :
    let s := owned (bits w m) (bits w n) rank q (bits w i) (bits w j)
    ∃ k≤24*w+13, Ticks (TM2.step machine) k
      ⟨some (.choose,.left false),v,s⟩
      ⟨none,some (decide (min m n≤j)),s⟩ := by
  obtain ⟨k,hk,h⟩ := physical_front hm hn hi hj rank q v
  exact ⟨k+1,by omega,ticks_join h (ticks_one rfl)⟩

open Turing.TM2to1 CountedTapeShuttle

def tapePolynomial (w : ℕ) : ℕ :=
  let T := 24*w+13
  T*(1+(2*(w+T)+3))

/-- Actual standard TM1 simulation of the standalone front on an
already encoded bank configuration. This does not claim a raw tape parser. -/
theorem physical_front_one_tape {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (rank q : List Bool)
    (hr : rank.length≤w) (hq : q.length≤w) (v : Register)
    (x : TapeCfg Alphabet Phase Register)
    (hx : TrCfg ⟨some (.choose,.left false),v,
      owned (bits w m) (bits w n) rank q (bits w i) (bits w j)⟩ x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial w,
      TrCfg ⟨none,some (decide (min m n≤j)),
        owned (bits w m) (bits w n) rank q (bits w i) (bits w j)⟩ y ∧
      Ticks (TM1.step (tr machine)) t x y := by
  obtain ⟨k,hk,h⟩ := physical_front_halt hm hn hi hj rank q v
  have hs : Bounded (owned (bits w m) (bits w n) rank q (bits w i) (bits w j)) w := by
    intro b
    cases b <;> simp [owned,bits_length,hr,hq]
  obtain ⟨y,t,ht,hy,he⟩ := translate_run machine h hx w 1 hs stack_calls
  refine ⟨y,t,ht.trans ?_,hy,he⟩
  simp only [tapePolynomial,mul_one,one_mul]
  exact Nat.mul_le_mul hk (by omega)


/-- Linkable one-tape front; all source flags remain in finite control. -/
theorem physical_front_active_one_tape {w m n i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (rank q : List Bool)
    (hr : rank.length≤w) (hq : q.length≤w) (v : Register)
    (x : TapeCfg Alphabet Phase Register)
    (hx : TrCfg ⟨some (.choose,.left false),v,
      owned (bits w m) (bits w n) rank q (bits w i) (bits w j)⟩ x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial w,
      TrCfg ⟨some (.done (decide (n≤m)) (decide (i<min m n)) (decide (j<min m n)),.left false),
        some (decide (min m n≤j)),
        owned (bits w m) (bits w n) rank q (bits w i) (bits w j)⟩ y ∧
      Ticks (TM1.step (tr machine)) t x y := by
  obtain ⟨k,hk,h⟩ := physical_front hm hn hi hj rank q v
  have hs : Bounded (owned (bits w m) (bits w n) rank q (bits w i) (bits w j)) w := by
    intro b
    cases b <;> simp [owned,bits_length,hr,hq]
  obtain ⟨y,t,ht,hy,he⟩ := translate_run machine h hx w 1 hs stack_calls
  refine ⟨y,t,ht.trans ?_,hy,he⟩
  simp only [tapePolynomial,mul_one,one_mul]
  exact Nat.mul_le_mul (by omega) (by omega)

end Patience.Orders.Query.RectangleFrontTM2
