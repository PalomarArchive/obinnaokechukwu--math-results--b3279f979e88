module
public import Patience.OrdersPaleyOuterDrain

/-! # Exact physical drain of the decoder and outer-owned banks -/
@[expose] public section
namespace Patience.Orders.Query.PaleyOuterDrainMachine

theorem decoder_write (l : Bool) (c : Body) (d : PaleyAddressDecodeMachine.Config) :
    decoder l (writeDecoder l c d)=d := by cases l <;> rfl

theorem decoder_write_self (l : Bool) (c : Body) : writeDecoder l c (decoder l c)=c := by
  cases c; cases l <;> rfl

theorem decoder_write_twice (l : Bool) (c : Body) (x y : PaleyAddressDecodeMachine.Config) :
    writeDecoder l (writeDecoder l c x) y=writeDecoder l c y := by cases l <;> rfl

theorem lift_decoder (n : ℕ) (l : Bool) (c : Body) (z q : PaleyDecoderDrainMachine.Config)
    (h : PaleyDecoderDrainMachine.nestedRun n z=q) :
    ∃ k≤n, run k (placeDecoder l c z)=placeDecoder l c q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeDecoder l c) h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have hn : ∀ j, PaleyDecoderDrainMachine.nestedRun j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j ij => simpa only [PaleyDecoderDrainMachine.nestedRun,PaleyDecoderDrainMachine.nestedStep,hz] using ij
      exact ⟨0,Nat.zero_le _,congrArg (placeDecoder l c) ((hn (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (PaleyDecoderDrainMachine.nestedStep z) h
      refine ⟨k+1,by omega,?_⟩
      have he : step (placeDecoder l c z)=placeDecoder l c (PaleyDecoderDrainMachine.nestedStep z) := by
        cases z with
        | mk p q =>
          cases hz
          cases l <;>
            simp only [step,placeDecoder,decoder_write,PaleyDecoderDrainMachine.nestedStep] <;>
            split <;> simp only [decoder_write_twice]
      change run k (step (placeDecoder l c z))=_
      rw [he,e]

theorem get_degree_write (b : DegreeBank) (c : Body) (xs : List Unit) :
    getDegree b (writeDegree b c xs)=xs := by cases b <;> rfl

theorem write_degree_self (b : DegreeBank) (c : Body) : writeDegree b c (getDegree b c)=c := by
  rcases c with ⟨p,⟨q,tw,a,s,x,y⟩,u,v,f,o⟩
  cases b <;> rfl

theorem write_degree_twice (b : DegreeBank) (c : Body) (xs ys : List Unit) :
    writeDegree b (writeDegree b c xs) ys=writeDegree b c ys := by cases b <;> rfl

theorem drain_degree (b : DegreeBank) (c : Body) (xs : List Unit) (h : getDegree b c=xs) :
    run (xs.length+1) ⟨.degree b,c⟩=⟨degreeNext b,writeDegree b c []⟩ := by
  induction xs generalizing c with
  | nil =>
    have e : writeDegree b c []=c := by rw [←h,write_degree_self]
    simp only [List.length_nil,run,step,h,e]
  | cons a xs ih =>
    have e := ih (writeDegree b c xs) (get_degree_write b c xs)
    rw [write_degree_twice] at e
    rw [List.length_cons]
    change run (xs.length+1) (step ⟨.degree b,c⟩)=_
    simpa only [step,h] using e

theorem drain_output (c : Body) (xs : List Bool) :
    run (xs.length+1) ⟨.result,{c with out := xs}⟩=⟨.done,{c with out := []}⟩ := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons]
    change run (xs.length+1) ⟨.result,{c with out := xs}⟩=_
    exact ih

def cleanDecoders (c : Body) : Body :=
  { c with
    left := PaleyDecoderDrainMachine.eraseFor PaleyDecoderDrainMachine.nestedInventory c.left
    right := PaleyDecoderDrainMachine.eraseFor PaleyDecoderDrainMachine.nestedInventory c.right}

def cleanOwners (c : Body) : Body :=
  { c with
    degree := {c.degree with source := [],scratch := [],copyA := [],copyB := []}
    out := []}

def cleaned (c : Body) : Body := cleanOwners (cleanDecoders c)

set_option maxHeartbeats 800000 in
theorem drain_decoders (c : Body) :
    ∃ n≤PaleyDecoderDrainMachine.costFor PaleyDecoderDrainMachine.nestedInventory c.left+
        PaleyDecoderDrainMachine.costFor PaleyDecoderDrainMachine.nestedInventory c.right+2,
      run n (start c)=⟨.degree .source,cleanDecoders c⟩ := by
  let inv := PaleyDecoderDrainMachine.nestedInventory
  let qL := PaleyDecoderDrainMachine.eraseFor inv c.left
  let qR := PaleyDecoderDrainMachine.eraseFor inv c.right
  let dL : Body := {c with left := qL}
  let dR := cleanDecoders c
  have eL := (PaleyDecoderDrainMachine.nested_decoder_drain c.left).1
  have hLs : placeDecoder true c (PaleyDecoderDrainMachine.start c.left)=start c := by
    change (⟨.decoder true (some .input),writeDecoder true c (decoder true c)⟩ : Config)=_
    rw [decoder_write_self]
    rfl
  obtain ⟨n,hn,hL⟩ := lift_decoder (PaleyDecoderDrainMachine.costFor inv c.left) true c
    (PaleyDecoderDrainMachine.start c.left) ⟨none,qL⟩ eL
  rw [hLs] at hL
  have hLx : run 1 (placeDecoder true c ⟨none,qL⟩)=
      placeDecoder false dL (PaleyDecoderDrainMachine.start c.right) := by
    change (⟨.decoder false (some .input),dL⟩ : Config)=⟨.decoder false (some .input),writeDecoder false dL (decoder false dL)⟩
    rw [decoder_write_self]
  have eR := (PaleyDecoderDrainMachine.nested_decoder_drain c.right).1
  obtain ⟨m,hm,hR⟩ := lift_decoder (PaleyDecoderDrainMachine.costFor inv c.right) false dL
    (PaleyDecoderDrainMachine.start c.right) ⟨none,qR⟩ eR
  have hRx : run 1 (placeDecoder false dL ⟨none,qR⟩)=⟨.degree .source,dR⟩ := rfl
  refine ⟨n+1+m+1,by dsimp only [inv] at hn hm; omega,?_⟩
  rw [run_add (n+1+m) 1,run_add (n+1) m,run_add n 1,hL,hLx,hR,hRx]

set_option maxHeartbeats 800000 in
theorem drain_owners (c : Body) :
    run (c.degree.source.length+1+(c.degree.scratch.length+1)+(c.degree.copyA.length+1)+
        (c.degree.copyB.length+1)+(c.out.length+1)) ⟨.degree .source,c⟩=⟨.done,cleanOwners c⟩ := by
  let s1 := writeDegree .source c []
  let s2 := writeDegree .scratch s1 []
  let s3 := writeDegree .copyA s2 []
  let s4 := writeDegree .copyB s3 []
  have d1 : run (c.degree.source.length+1) ⟨.degree .source,c⟩=⟨.degree .scratch,s1⟩ :=
    drain_degree .source c c.degree.source rfl
  have d2 : run (c.degree.scratch.length+1) ⟨.degree .scratch,s1⟩=⟨.degree .copyA,s2⟩ :=
    drain_degree .scratch s1 c.degree.scratch rfl
  have d3 : run (c.degree.copyA.length+1) ⟨.degree .copyA,s2⟩=⟨.degree .copyB,s3⟩ :=
    drain_degree .copyA s2 c.degree.copyA rfl
  have d4 : run (c.degree.copyB.length+1) ⟨.degree .copyB,s3⟩=⟨.result,s4⟩ :=
    drain_degree .copyB s3 c.degree.copyB rfl
  have d5 : run (c.out.length+1) ⟨.result,s4⟩=⟨.done,cleanOwners c⟩ := by
    have hout : s4.out=c.out := rfl
    have e : {s4 with out := c.out}=s4 := by rw [←hout]
    calc
      _ = run (c.out.length+1) ⟨.result,{s4 with out := c.out}⟩ :=
        congrArg (fun q : Body => run (c.out.length+1) ⟨.result,q⟩) e.symm
      _ = ⟨.done,{s4 with out := []}⟩ := drain_output s4 c.out
      _ = ⟨.done,cleanOwners c⟩ := rfl
  let b := c.degree.source.length+1
  let d := c.degree.scratch.length+1
  let e := c.degree.copyA.length+1
  let f := c.degree.copyB.length+1
  let g := c.out.length+1
  change run (b+d+e+f+g) ⟨.degree .source,c⟩=_
  rw [run_add (b+d+e+f) g,run_add (b+d+e) f,run_add (b+d) e,run_add b d]
  change run (c.out.length+1) (run (c.degree.copyB.length+1) (run (c.degree.copyA.length+1)
    (run (c.degree.scratch.length+1) (run (c.degree.source.length+1) ⟨.degree .source,c⟩))))=_
  rw [d1,d2,d3,d4,d5]

/-- The existing outer banks only: two embedded decoders, four real
fanout stacks and the output bank. FullField is retained. -/
theorem drain_outer (c : Body) : ∃ n≤price c, run n (start c)=⟨.done,cleaned c⟩ := by
  obtain ⟨n,hn,h⟩ := drain_decoders c
  let m := c.degree.source.length+1+(c.degree.scratch.length+1)+(c.degree.copyA.length+1)+
        (c.degree.copyB.length+1)+(c.out.length+1)
  have hd : run m ⟨.degree .source,cleanDecoders c⟩=⟨.done,cleaned c⟩ :=
    drain_owners (cleanDecoders c)
  refine ⟨n+m,by unfold price; dsimp only [m]; omega,?_⟩
  rw [run_add n m,h,hd]

theorem cleaned_field (c : Body) : (cleaned c).field=c.field := rfl

end Patience.Orders.Query.PaleyOuterDrainMachine
