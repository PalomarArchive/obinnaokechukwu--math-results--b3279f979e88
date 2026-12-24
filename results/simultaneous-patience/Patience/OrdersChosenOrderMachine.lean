module
public import Patience.OrdersRectanglePhysicalGreedyBound

/-! # Physical chosen-order output from a binary cap
Use the existing original greedy recipe stages without any rectangle
setup or queried entry. The output is the exact chosen order, in
canonical binary, not an existential order or a residue in the frame. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderMachine
open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev InputWire := SqrtSquareWireMachine.Config
abbrev Length := RecipeLengthMachine.Config
abbrev Levels := RecipeLevelsFromLengthMachine.Config
abbrev Choose := RecipeBinaryStockChooser.Config
abbrev Init := RecipeStartStockMachine.Config
abbrev Trace := RecipeGreedyTraceMachine.Config

structure LevelResidue where
  wire : InputWire
  width : Tape
  log : RecipeLevelsMachine.LogFrame
  level : RecipeBaseFactorMachine.Kept

structure TraceResidue where
  level : LevelResidue
  choose : RecipeBinaryStockChooser.Parked
  seed : RecipeStartStockMachine.AfterCopy
  zero : Word
  two : Word

structure OutputResidue where
  trace : TraceResidue
  greedy : RecipeGreedyTraceMachine.Kept
  digits : RecipeGreedyTraceMachine.Digits

inductive Config
  | length (e : Tape) (c : Length)
  | levels (w : InputWire) (cap : Word) (c : Levels)
  | choose (p : LevelResidue) (c : Choose)
  | init (p : LevelResidue) (r : RecipeBinaryStockChooser.Parked) (c : Init)
  | trace (p : TraceResidue) (c : Trace)
  | output (p : OutputResidue) (c : Length)

def step : Config → Config
  | .length e c =>
    match c.pc with
    | .done => .levels c.wire c.out (RecipeLevelsFromLengthMachine.start c.count e)
    | _ => .length e (RecipeLengthMachine.step c)
  | .levels w cap (.levels t (.done f r)) =>
    .choose ⟨w,t,f,RecipeBaseFactorMachine.keep r⟩ (RecipeBinaryStockChooser.start r.out cap)
  | .levels w cap c => .levels w cap (RecipeLevelsFromLengthMachine.step c)
  | .choose p (.choose r (.done d t cap)) => .init p r (RecipeStartStockMachine.start d t cap)
  | .choose p c => .choose p (RecipeBinaryStockChooser.step c)
  | .init p r (.power f z (.done a c)) =>
    let h := f.held.prior.prior
    .trace ⟨p,r,RectangleGreedyTraceMachine.moved f,z,a⟩
      (RecipeGreedyTraceMachine.start [] h.held.level h.held.template h.cap c)
  | .init p r c => .init p r (RecipeStartStockMachine.step c)
  | .trace p (.done f ds) =>
    .output ⟨p,{f with product := []},ds⟩ (RecipeLengthMachine.start f.product)
  | .trace p c => .trace p (RecipeGreedyTraceMachine.step c)
  | .output p c => .output p (RecipeLengthMachine.step c)

def start (e : Tape) (bs : Word) : Config := .length e (RecipeLengthMachine.start bs)

def result : Config → Option Word
  | .output _ c => if c.pc=.done then some c.out else none
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) := ∃ k≤n, run k c=z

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

theorem length_lift (e : Tape) (n : ℕ) {c z : Length} (h : RecipeLengthMachine.run n c=z) :
    Within n (.length e c) (.length e z) := by
  refine lift (Config.length e) RecipeLengthMachine.run RecipeLengthMachine.step
    (fun c => c.pc=.done) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n c z h
  · intro a ha
    simp only [RecipeLengthMachine.step,ha]
  · intro a ha
    unfold step
    cases hh : a.pc <;> first | exact False.elim (ha hh) | simp only [hh]

theorem levels_lift (w : InputWire) (cap : Word) (n : ℕ) {c z : Levels}
    (h : RecipeLevelsFromLengthMachine.run n c=z) : Within n (.levels w cap c) (.levels w cap z) := by
  let stop : Levels → Prop := fun c => ∃ t f r, c=.levels t (.done f r)
  refine lift (Config.levels w cap) RecipeLevelsFromLengthMachine.run RecipeLevelsFromLengthMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n c z h
  · rintro _ ⟨t,f,r,rfl⟩
    rfl
  · intro a ha
    cases a with
    | levels t k => cases k <;> first | rfl | exact False.elim (ha ⟨_,_,_,rfl⟩)
    | _ => rfl

theorem choose_lift (p : LevelResidue) (n : ℕ) {c z : Choose}
    (h : RecipeBinaryStockChooser.run n c=z) : Within n (.choose p c) (.choose p z) := by
  let stop : Choose → Prop := fun c => ∃ r d t x, c=.choose r (.done d t x)
  refine lift (Config.choose p) RecipeBinaryStockChooser.run RecipeBinaryStockChooser.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n c z h
  · rintro _ ⟨r,d,t,x,rfl⟩
    rfl
  · intro a ha
    cases a with
    | choose r k => cases k <;> first | rfl | exact False.elim (ha ⟨_,_,_,_,rfl⟩)
    | _ => rfl

theorem init_lift (p : LevelResidue) (r : RecipeBinaryStockChooser.Parked)
    (n : ℕ) {c z : Init} (h : RecipeStartStockMachine.run n c=z) :
    Within n (.init p r c) (.init p r z) := by
  let stop : Init → Prop := fun c => ∃ f z a b, c=.power f z (.done a b)
  refine lift (Config.init p r) RecipeStartStockMachine.run RecipeStartStockMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n c z h
  · rintro _ ⟨f,z,a,b,rfl⟩
    rfl
  · intro a ha
    cases a with
    | power f spare k => cases k <;> first | rfl | exact False.elim (ha ⟨_,_,_,_,rfl⟩)
    | _ => rfl

theorem trace_lift (p : TraceResidue) (n : ℕ) {c z : Trace}
    (h : RecipeGreedyTraceMachine.run n c=z) : Within n (.trace p c) (.trace p z) := by
  let stop : Trace → Prop := fun c => ∃ f ds, c=.done f ds
  refine lift (Config.trace p) RecipeGreedyTraceMachine.run RecipeGreedyTraceMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n c z h
  · rintro _ ⟨f,ds,rfl⟩
    rfl
  · intro a ha
    cases a <;> first | rfl | exact False.elim (ha ⟨_,_,rfl⟩)

theorem output_run (p : OutputResidue) (n : ℕ) (c : Length) :
    run n (.output p c)=.output p (RecipeLengthMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def price (A R : ℕ) :=
  let u := inputLength R
  let L := lastLevel A R+1
  let w := W L R
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  (8*u+6)+1+RecipeLevelsFromLengthMachine.price A u+1+
    RecipeBinaryStockChooser.price (initWidth A u) L R+1+
    RecipeStartStockMachine.price w d e+1+
    RecipeGreedyTraceMachine.price w L 0 d+1+(8*w+6)

set_option maxRecDepth 2048 in
theorem physical_chosen_order (A R : ℕ) (hR : 0<R) :
    let u := inputLength R
    let r := width (recipe A R)
    ∃ k≤price A R, result (run k (start (List.replicate (A+1) ()) (bits u R)))=
        some (bits (inputLength r) r) := by
  let u := inputLength R
  let L := lastLevel A R+1
  let w := W L R
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  let b := List.replicate (A+1) ()
  let x := bits u R
  let t := List.replicate w false
  let a := bits w (2^e)
  let ds := (RecipeGreedyTraceMachine.trace R d 0 (2^e)).reverse
  let wire : InputWire := ⟨.done,x,[],[]⟩
  let z : Config := start b x
  let v : Config := .levels wire x
    (RecipeLevelsFromLengthMachine.start (List.replicate u ()) b)
  have hl : 0<u := Nat.succ_pos _
  have hr : R<2^u := (inputLength_bits hR).2
  obtain ⟨m,hm,hM⟩ := RecipeLengthMachine.physical_length hr
  have h0 : Within (8*u+6) z (.length b ⟨.done,wire,List.replicate u (),x⟩) := by
    obtain ⟨n,hn,hN⟩ := length_lift b m hM
    exact ⟨n,hn.trans hm,hN⟩
  have e0 : step (.length b ⟨.done,wire,List.replicate u (),x⟩)=v := rfl
  obtain ⟨n,hn,hN⟩ := RecipeLevelsFromLengthMachine.physical_frame A u
  obtain ⟨p,hp,f,r,hP,hout⟩ := RecipeLevelsMachine.physical_buildLevels A u hl
  let wt := List.replicate (initWidth A u+1) ()
  have h1 : Within (RecipeLevelsFromLengthMachine.price A u) v
      (.levels wire x (.levels wt (.done f r))) := by
    have eq := RecipeLevelsFromLengthMachine.run_add n p (RecipeLevelsFromLengthMachine.start
      (List.replicate u ()) b)
    rw [hN,RecipeLevelsFromLengthMachine.levels_run,hP] at eq
    obtain ⟨k,hk,hK⟩ := levels_lift wire x (n+p) eq
    exact ⟨k,hk.trans (Nat.add_le_add hn hp),hK⟩
  let p0 : LevelResidue := ⟨wire,wt,f,RecipeBaseFactorMachine.keep r⟩
  have hL : (buildLevels A u).1=L := (buildLevels_spec A u hl).1
  have e1 : step (.levels wire x (.levels wt (.done f r))) =
      .choose p0 (RecipeBinaryStockChooser.start (bits (initWidth A u) L) x) := by
    change Config.choose p0 (RecipeBinaryStockChooser.start r.out x)=_
    rw [hout,hL]
  obtain ⟨q,hq,p1,hQ⟩ := RecipeBinaryStockChooser.physical_binary_chooser_frame
    (R := R) (RectangleStockDepthMachine.level_fits A R)
  have hd : (chooseDigit (testStock L R) L).1=d := (plannedDepth_spec A R).1
  rw [hd] at hQ
  have h2 : Within (RecipeBinaryStockChooser.price (initWidth A u) L R)
      (.choose p0 (RecipeBinaryStockChooser.start (bits (initWidth A u) L) x))
      (.choose p0 (.choose p1 (.done (List.replicate d ()) t (bits w R)))) := by
    obtain ⟨k,hk,hK⟩ := choose_lift p0 q hQ
    exact ⟨k,hk.trans hq,hK⟩
  have e2 : step (.choose p0 (.choose p1 (.done (List.replicate d ()) t (bits w R)))) =
      .init p0 p1 (RecipeStartStockMachine.start (List.replicate d ()) t (bits w R)) := rfl
  have hstock : stock d≤R := depth_fits hR A
  have hw : 2<2^w := (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold w W; omega))
  have hcap : R<2^w := capWidth L R
  obtain ⟨j,hj,p2,hJ,_,_,hf,ha⟩ := RecipeStartStockMachine.physical_init_frame t
    (List.length_replicate ..) R d hw hcap (hstock.trans_lt hcap)
  have h3 : Within (RecipeStartStockMachine.price w d e)
      (.init p0 p1 (RecipeStartStockMachine.start (List.replicate d ()) t (bits w R)))
      (.init p0 p1 (.power p2 (bits w 0) (.done (bits w 2) a))) := by
    obtain ⟨k,hk,hK⟩ := init_lift p0 p1 j hJ
    exact ⟨k,hk.trans hj,hK⟩
  let p3 : TraceResidue := ⟨p0,p1,RectangleGreedyTraceMachine.moved p2,bits w 0,bits w 2⟩
  have e3 : step (.init p0 p1 (.power p2 (bits w 0) (.done (bits w 2) a))) =
      .trace p3 (RecipeGreedyTraceMachine.start [] (List.replicate d ()) t (bits w R) a) := by
    change Config.trace p3 (RecipeGreedyTraceMachine.start [] p2.held.prior.prior.held.level
      p2.held.prior.prior.held.template p2.held.prior.prior.cap a)=_
    rw [hf,ha]
  have hq0 : R/stock d≠0 := ne_of_gt ((Nat.le_div_iff_mul_le (stock_pos d)).2
    (by simpa only [Nat.one_mul] using hstock))
  have hfit : 2^e*reserve 0 d≤R := by
    rw [reserve_zero]
    exact (Nat.le_div_iff_mul_le (stock_pos d)).mp (Nat.pow_log_le_self 2 hq0)
  have hlim : 0+d≤L := by
    rw [Nat.zero_add]
    exact Nat.findGreatest_le (P := fun n => stock n≤R) L
  let r0 := width (recipe A R)
  let f0 : RecipeGreedyTraceMachine.Kept := ⟨List.replicate d (),t,bits w R,bits w r0⟩
  obtain ⟨g,hg,hG⟩ := RecipeGreedyTraceMachine.physical_trace L R t (List.length_replicate ..)
    0 d (2^e) [] (by positivity) hlim hfit
  simp only [List.replicate_zero,Nat.zero_add,List.append_nil] at hG
  have hetrace : pass R d 0 (2^e)=r0 := RectangleGreedyTraceMachine.order_trace_recipe A R
  rw [hetrace] at hG
  have h4 : Within (RecipeGreedyTraceMachine.price w L 0 d)
      (.trace p3 (RecipeGreedyTraceMachine.start [] (List.replicate d ()) t (bits w R) a))
      (.trace p3 (.done f0 ds)) := by
    obtain ⟨k,hk,hK⟩ := trace_lift p3 g hG
    exact ⟨k,hk.trans hg,hK⟩
  let p4 : OutputResidue := ⟨p3,{f0 with product := []},ds⟩
  have e4 : step (.trace p3 (.done f0 ds))=.output p4 (RecipeLengthMachine.start (bits w r0)) := rfl
  obtain ⟨k,hk,hK⟩ := RecipeLengthMachine.physical_length ((recipe_fits A R hR).trans_lt hcap)
  have h5 : Within (8*w+6) (.output p4 (RecipeLengthMachine.start (bits w r0)))
      (.output p4 ⟨.done,⟨.done,bits w r0,[],[]⟩,List.replicate (inputLength r0) (),bits (inputLength r0) r0⟩) :=
    ⟨k,hk,by rw [output_run,hK]⟩
  have s0 := join (join h0 (one e0)) h1
  have s1 := join (join s0 (one e1)) h2
  have s2 := join (join s1 (one e2)) h3
  have s3 := join (join s2 (one e3)) h4
  obtain ⟨y,hy,hY⟩ := join (join s3 (one e4)) h5
  exact ⟨y,hy,by rw [hY]; rfl⟩

def polynomial (A u : ℕ) :=
  RectanglePhysicalGreedyBound.greedyPolynomial A u+1+(8*(96*(u^(A+1))^2+u+13)+6)

theorem price_le (A R : ℕ) (hR : 0<R) : price A R≤polynomial A (inputLength R) := by
  let u := inputLength R
  have hh : R<2^u := (inputLength_bits hR).2
  have hg := RectanglePhysicalGreedyBound.physical_greedy_uniform A u R hR hh
  have hw := (RectanglePhysicalSuffixBound.width_from_length A R u hR hh).2
  have ha : price A R≤RectangleGreedyTraceMachine.price A u R+1+(8*W (lastLevel A R+1) R+6) := by
    unfold price RectangleGreedyTraceMachine.price RectangleStockInitMachine.price
      RectangleStockDepthMachine.price RectangleLevelMachine.price RectangleRecipeInputMachine.price
    dsimp only
    omega
  exact ha.trans (Nat.add_le_add (Nat.add_le_add_right hg 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hw) 6))

theorem selected_order_uniform (A R : ℕ) (hR : 0<R) :
    let u := inputLength R
    let r := width (recipe A R)
    ∃ k≤polynomial A u, result (run k (start (List.replicate (A+1) ()) (bits u R)))=
      some (bits (inputLength r) r) := by
  obtain ⟨k,hk,h⟩ := physical_chosen_order A R hR
  exact ⟨k,hk.trans (price_le A R hR),h⟩

end Patience.Orders.Query.ChosenOrderMachine
