module
public import Patience.OrdersRecipeLabelPrefixMachine

/-! # Actual grid/pin/pad/right branch tests of labelRun
Comparisons consume and restore their real operand banks. The non-grid path
moves the computed difference into the next child, leaving only the distinct
previous operand banks behind. A grid terminal exposes the two original
division operands without running the division yet. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLabelBranchesMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Cond := RecipePairConditional.Config
abbrev Out := RecipePairConditional.Output

structure Later where
  first : Word
  square : Word
  padding : Word
deriving DecidableEq, Repr

structure Last where
  first : Word
  square : Word
  second : Word
  order : Word
deriving DecidableEq, Repr

inductive Config
  | testGrid (order padding : Word) (c : Cond)
  | testPin (f : Later) (c : Cond)
  | testPad (f : Last) (c : Cond)
  | grid (order padding : Word) (a : Out)
  | pin (f : Later) (a : Out)
  | pad (f : Last) (a : Out)
  | right (f : Last) (a : Out)
deriving DecidableEq, Repr

inductive Output
  | gridInput (offset order : Word)
  | pin (v : Word)
  | pad (v : Word)
  | right
deriving DecidableEq, Repr

abbrev Control := (Fin 3 × RecipePairConditional.Control) ⊕ Fin 4

def control : Config → Control
  | .testGrid _ _ c => .inl (0,RecipePairConditional.control c)
  | .testPin _ c => .inl (1,RecipePairConditional.control c)
  | .testPad _ c => .inl (2,RecipePairConditional.control c)
  | .grid .. => .inr 0
  | .pin .. => .inr 1
  | .pad .. => .inr 2
  | .right .. => .inr 3

def step : Config → Config
  | .testGrid r p (.done z) =>
    if z.ge then .testPin ⟨z.left,z.right,p⟩ (RecipePairConditional.start z.difference r)
    else .grid r p z
  | .testGrid r p c => .testGrid r p (RecipePairConditional.step c)
  | .testPin f (.done z) =>
    if z.ge then .testPad ⟨f.first,f.square,z.left,z.right⟩
      (RecipePairConditional.start z.difference f.padding)
    else .pin f z
  | .testPin f c => .testPin f (RecipePairConditional.step c)
  | .testPad f (.done z) => if z.ge then .right f z else .pad f z
  | .testPad f c => .testPad f (RecipePairConditional.step c)
  | q => q

def start (s r rr p : Word) : Config := .testGrid r p (RecipePairConditional.start s rr)

def result : Config → Option Output
  | .grid r _ z => some (.gridInput z.left r)
  | .pin _ z => some (.pin z.left)
  | .pad _ z => some (.pad z.left)
  | .right .. => some .right
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

theorem lift {C : Type} (f : C → Config) (r : ℕ → C → C) (s : C → C) (stop : C → Prop)
    (zero : ∀ x, r 0 x=x) (succ : ∀ n x, r (n+1) x=r n (s x))
    (stable : ∀ x, stop x → s x=x)
    (drive : ∀ x, ¬stop x → step (f x)=f (s x))
    (n : ℕ) (a z : C) (e : r n a=z) : Within n (f a) (f z) := by
  have still (x : C) (h : stop x) : ∀ i, r i x=x := by
    intro i
    induction i with
    | zero => exact zero _
    | succ i ih => rwa [succ,stable _ h]
  induction n generalizing a with
  | zero =>
    rw [zero] at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : stop a
    · rw [still _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · rw [succ] at e
      obtain ⟨k,hk,he⟩ := ih (s a) e
      exact ⟨k+1,by omega,by simpa only [run,drive _ h] using he⟩

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem cond_lift (f : Cond → Config)
    (drive : ∀ c, (¬∃ r, c=.done r) → step (f c)=f (RecipePairConditional.step c))
    (n : ℕ) (q z : Cond) (h : RecipePairConditional.Within n q z) : Within n (f q) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipePairConditional.run RecipePairConditional.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩;rfl) drive k q z he)

def price (w : ℕ) : ℕ := 63*w+33

def sourceBranches (w s r rr p : ℕ) : Output :=
  let c := conditional w s rr
  if !c.1.2 then .gridInput (bits w s) (bits w r)
  else
    let h := conditional w c.1.1 r
    if !h.1.2 then .pin (bits w c.1.1)
    else
      let t := conditional w h.1.1 p
      if !t.1.2 then .pad (bits w h.1.1) else .right

theorem physical_branches {w s r rr p : ℕ} (hs : s<2^w) (hr : r<2^w)
    (hrr : rr<2^w) (hp : p<2^w) :
    ∃ z, Within (price w) (start (bits w s) (bits w r) (bits w rr) (bits w p)) z ∧
      result z=some (sourceBranches w s r rr p) := by
  let rs := bits w r
  let ps := bits w p
  let xs := bits w s
  let sq := bits w rr
  let c := conditional w s rr
  let a : Out := ⟨xs,sq,bits w c.1.1,c.1.2⟩
  have H0 := cond_lift (.testGrid rs ps)
    (by intro q h; cases q <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
    _ _ _ (RecipePairConditional.physical_conditional hs hrr)
  by_cases hc : c.1.2=true
  · let l : Later := ⟨xs,sq,ps⟩
    let h := conditional w c.1.1 r
    let b : Out := ⟨bits w c.1.1,rs,bits w h.1.1,h.1.2⟩
    have ha : c.1.1<2^w := by
      dsimp [c]
      rw [conditional_spec hs hrr]
      change (if s < rr then s else s-rr)<2^w
      split <;> omega
    have E0 : step (.testGrid rs ps (.done a))=.testPin l (RecipePairConditional.start a.difference rs) := by
      simp [step,a,l,hc]
    have H1 := join (join H0 (one E0)) (cond_lift (.testPin l)
      (by intro q hq; cases q <;> first | rfl | exact False.elim (hq ⟨_,rfl⟩))
      _ _ _ (RecipePairConditional.physical_conditional ha hr))
    by_cases hb : h.1.2=true
    · let j : Last := ⟨xs,sq,b.left,b.right⟩
      let t := conditional w h.1.1 p
      let d : Out := ⟨bits w h.1.1,ps,bits w t.1.1,t.1.2⟩
      have hd : h.1.1<2^w := by
        dsimp [h]
        rw [conditional_spec ha hr]
        change (if c.1.1 < r then c.1.1 else c.1.1-r)<2^w
        split <;> omega
      have E1 : step (.testPin l (.done b))=.testPad j (RecipePairConditional.start b.difference ps) := by
        simp [step,b,j,l,hb]
      have H2 := join (join H1 (one E1)) (cond_lift (.testPad j)
        (by intro q hq; cases q <;> first | rfl | exact False.elim (hq ⟨_,rfl⟩))
        _ _ _ (RecipePairConditional.physical_conditional hd hp))
      by_cases ht : t.1.2=true
      · have E2 : step (.testPad j (.done d))=.right j d := by simp [step,d,ht]
        exact ⟨.right j d,widen (by unfold price RecipePairConditional.price; omega) (join H2 (one E2)),
          by
            simp only [c,h,t] at hc hb ht
            simp [sourceBranches,result,hc,hb,ht]⟩
      · have htf : t.1.2=false := Bool.eq_false_of_not_eq_true ht
        have E2 : step (.testPad j (.done d))=.pad j d := by simp [step,d,htf]
        exact ⟨.pad j d,widen (by unfold price RecipePairConditional.price; omega) (join H2 (one E2)),
          by
            simp only [c,h,t] at hc hb htf
            simp [sourceBranches,result,d,h,c,hc,hb,htf]⟩
    · have hbf : h.1.2=false := Bool.eq_false_of_not_eq_true hb
      have E1 : step (.testPin l (.done b))=.pin l b := by simp [step,b,hbf]
      exact ⟨.pin l b,widen (by unfold price RecipePairConditional.price; omega) (join H1 (one E1)),
        by
          simp only [c,h] at hc hbf
          simp [sourceBranches,result,b,c,hc,hbf]⟩
  · have hcf : c.1.2=false := Bool.eq_false_of_not_eq_true hc
    have E0 : step (.testGrid rs ps (.done a))=.grid rs ps a := by simp [step,a,hcf]
    exact ⟨.grid rs ps a,widen (by unfold price RecipePairConditional.price; omega) (join H0 (one E0)),
      by
        simp only [c] at hcf
        simp [sourceBranches,result,a,xs,rs,hcf]⟩

end Patience.Orders.Query.RecipeLabelBranchesMachine
