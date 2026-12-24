module
public import Patience.EqualizerTourExplicit
public import Patience.TourQuery

/-! # Integer payoff queries from Boolean Hadamard entries
The signed-border evaluator below never constructs an inverse or follows
a walk. Its output is a natural number on the specified payoff grid. -/
@[expose] public section
namespace Patience.TourOracle
open Matrix Tour TourBorder

abbrev Oracle := ℕ → ℕ → Bool
def asSign (b : Bool) : ℝ := if b then 1 else -1
def asTable (k : ℕ) (B : Oracle) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun i j => asSign (B i j)

/-- The nonconstant-column number for an actual group arrow is in range. -/
theorem targetColumn_lt {r i j : ℕ} (h : admissibleArrow r i j) : targetColumn i j < r := by
  obtain ⟨hi,hj,hij⟩ := h
  unfold targetColumn
  split <;> omega

def mainEntry (B : Oracle) {k : ℕ} (q : ℕ) (x y : Fin (k+1) × Fin (k+1)) : ℕ :=
  if x.2=y.2 then (if x=y then 1 else 0)
  else match successorTarget (k+1) y.2 x.2 with
    | none => 0
    | some n => if B x.1 (targetColumn x.2 n) = B y.1 (targetColumn y.2 x.2) then 0 else q

theorem mainEntry_real {k : ℕ} (B : Oracle) (q : ℕ) (x y : Fin (k+1) × Fin (k+1)) :
    query (asTable k B) q x y = (mainEntry B q x y : ℝ) := by
  unfold query mainEntry
  by_cases hx : x.2=y.2
  · simp [hx]
  · simp only [ite_eq_right hx]
    have h : admissibleArrow (k+1) y.2 x.2 := ⟨y.2.isLt,x.2.isLt,fun e => hx (Fin.ext e.symm)⟩
    cases he : successorTarget (k+1) y.2 x.2 with
    | none => simp
    | some n =>
      have h₁ := targetColumn_lt h
      have h₂ := targetColumn_lt (valid_successor h he)
      simp only [signAt,dite_eq_left h₁,dite_eq_left h₂,asTable,asSign]
      cases B x.1 (targetColumn x.2 n) <;> cases B y.1 (targetColumn y.2 x.2) <;> simp <;> ring

def pinEntry {k : ℕ} (B : Oracle) (q : ℕ) : Pinned k → Pinned k → ℕ
  | .inl x,.inl y => mainEntry B q x y
  | .inl x,.inr g => if x.2=g then 1 else 0
  | .inr g,.inl y => if y=(0,g) then 1 else 0
  | .inr _,.inr _ => 0

def paddedEntry {k p : ℕ} (B : Oracle) (q : ℕ) : Padded k p → Padded k p → ℕ
  | .inl x,.inl y => pinEntry B q x y
  | .inr x,.inr y => if x=y then 1 else 0
  | _,_ => 0

theorem paddedEntry_real {k p : ℕ} (B : Oracle) (hg : (asTable k B)ᵀ*(asTable k B) = ((k+1:ℕ):ℝ) • 1)
    (hc : ∀ i, asTable k B i 0=1) (q : ℕ) (x y : Padded k p) :
    padded (asTable k B) hg q p x y = (paddedEntry B q x y : ℝ) := by
  rcases x with (x|g)|i <;> rcases y with (y|j)|t
  · exact (query_eq_grid_main _ hg hc _ _ _).trans (mainEntry_real B q x y)
  · simp only [padded,gridPinned,Frame.phys,fromBlocks_apply₁₁,fromBlocks_apply₁₂,grid_E _ hg hc,
      paddedEntry,pinEntry]; split <;> simp
  · change (0:ℝ)=(0:ℕ); simp
  · change groupRead 0 g y = (if y=(0,g) then (1:ℕ) else 0 : ℕ)
    simp [groupRead]
  · change (0:ℝ)=(0:ℕ); simp
  · change (0:ℝ)=(0:ℕ); simp
  · change (0:ℝ)=(0:ℕ); simp
  · change (0:ℝ)=(0:ℕ); simp
  · change (1 : Matrix (Fin p) (Fin p) ℝ) i t = (if i=t then (1:ℕ) else 0 : ℕ)
    simp [Matrix.one_apply]

def firstBit (B : Oracle) {k p : ℕ} : Padded k p → Bool
  | .inl (.inl x) => B x.1 (targetColumn x.2 (firstTarget x.2))
  | .inl (.inr _) => false
  | .inr _ => true

theorem firstBit_eq {k p : ℕ} (hk : 2 ≤ k) (B : Oracle) :
    rightBits hk (asTable k B) p = firstBit B := by
  funext i
  rcases i with (x|g)|a
  · have hv := (Classical.choose_spec (first_departure hk x.2)).1
    change (orderedArrows k (visit hk x.2)).val = _ at hv
    have he := label_column k (visit hk x.2)
    rw [hv] at he
    change decide (asSign (B x.1 (col k (visit hk x.2)))=1) = _
    rw [he]
    change decide (asSign (B x.1 (targetColumn x.2 (firstTarget x.2)))=1) = B x.1 _
    cases B x.1 (targetColumn x.2 (firstTarget x.2)) <;> norm_num [asSign]
  · rfl
  · rfl

def bitNat (b : Bool) : ℕ := if b then 1 else 0

def coreEntry {k p : ℕ} (B : Oracle) (q : ℕ) : Aux (Padded k p) → Aux (Padded k p) → ℕ
  | .inl _,.inl _ => 1
  | .inl _,.inr (.inl j) => bitNat (leftBits k p j)
  | .inr (.inl i),.inr (.inl j) => paddedEntry B q i j
  | .inr (.inl i),.inr (.inr _) => bitNat (firstBit B i)
  | .inr (.inr _),.inr (.inr _) => 1
  | _,_ => 0

private theorem bit_real (b : Bool) : bitEntry b = (bitNat b : ℝ) := by cases b <;> norm_num [bitNat,bitEntry]

theorem coreEntry_real {k p : ℕ} (hk : 2 ≤ k) (B : Oracle)
    (hg : (asTable k B)ᵀ*(asTable k B) = ((k+1:ℕ):ℝ) • 1)
    (hc : ∀ i, asTable k B i 0=1) (q : ℕ) (x y : Aux (Padded k p)) :
    core (padded (asTable k B) hg q p) (leftBits k p) (rightBits hk (asTable k B) p) x y =
      (coreEntry B q x y : ℝ) := by
  rw [firstBit_eq]
  rcases x with ⟨⟩|(i|⟨⟩) <;> rcases y with ⟨⟩|(j|⟨⟩) <;>
    simp [core,conversionCore,coreEntry,bit_real,paddedEntry_real B hg hc]

def inside (B : Oracle) {k p : ℕ} (q : ℕ) : TourAction k p → TourAction k p → ℕ
  | some i,some j => coreEntry B q i j
  | _,_ => 0

def signedBit {α : Type*} (w : α → Bool) : Option (Aux α) → Bool
  | none => false
  | some i => selector w i

/-- The query on the final game, including padding, auxiliary slots and the
outside border. The only arithmetic after the sign queries is comparison
or subtraction from the original grid parameter q. -/
def entry {k p : ℕ} (B : Oracle) (q : ℕ) (x y : TourAction k p) : ℕ :=
  let c := inside B q x y
  if signedBit (firstBit B) x = signedBit (leftBits k p) y then c else q-c

theorem entry_real {k p : ℕ} (hk : 2 ≤ k) (B : Oracle)
    (hg : (asTable k B)ᵀ*(asTable k B)=((k+1:ℕ):ℝ) • 1)
    (hc : ∀ i, asTable k B i 0=1) (q : ℕ) (hq : 0 < q) (x y : TourAction k p) :
    game q (padded (asTable k B) hg q p) (leftBits k p) (rightBits hk (asTable k B) p) x y =
      (entry B q x y : ℝ) := by
  let A := padded (asTable k B) hg (q:ℝ) p
  let w := leftBits k p
  let v := rightBits hk (asTable k B) p
  let C := core A w v
  have hs (i j : Fin (k+1)) : asTable k B i j = 1 ∨ asTable k B i j = -1 := by
    unfold asTable asSign; split <;> simp
  have hA : IsPayoffGrid q A := by
    intro i j; obtain ⟨t,he⟩ := padded_grid _ hg hc hs q hq p i j
    exact ⟨t,by omega,he⟩
  have hC := TourBorder.core_grid q hq A w v hA
  have hraw : rawBorder q C x y = (q:ℝ)-2*(inside B q x y : ℕ) := by
    cases x <;> cases y <;> simp [rawBorder,inside,C,A,w,v,coreEntry_real hk B hg hc]
  have hle : inside B q x y ≤ q := by
    rcases x with _|x <;> rcases y with _|y <;> try exact Nat.zero_le _
    obtain ⟨t,ht,he⟩ := hC x y
    change core A w v x y = (t:ℝ) at he
    rw [show core A w v x y = _ from coreEntry_real hk B hg hc q x y] at he
    exact (Nat.cast_inj.mp he).le.trans ht
  have hsigned (z : Padded k p → Bool) (a : TourAction k p) :
      borderSign (selector z) a = (if signedBit z a then (-1:ℝ) else 1) := by
    cases a with
    | none => rfl
    | some a => cases h : selector z a <;> norm_num [borderSign,signedBit,bitEntry,h]
  change ((q:ℝ)+(-1)*borderSign (selector v) x*rawBorder q C x y*borderSign (selector w) y)/2 = _
  rw [hsigned,hsigned,hraw,show v = firstBit B from firstBit_eq hk B]
  change _ = Nat.cast (if signedBit (firstBit B) x = signedBit w y then inside B q x y else q - inside B q x y)
  cases signedBit (firstBit B) x <;> cases signedBit w y <;> simp [Nat.cast_sub hle] <;> ring

end Patience.TourOracle
