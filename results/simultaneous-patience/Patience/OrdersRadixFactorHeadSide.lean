module
public import Patience.OrdersRadixFactorHeadRefinement

/-! # Verified complete physical routing of one mixed-radix coordinate -/
@[expose] public section
namespace Patience.Orders.Query.RadixFactorHeadMachine

open Patience.Orders.Binary

def sidePrice (w : ℕ) : ℕ := DivisionMachine.divisionPrice (w+1) w+6*w+4

def sideEnd (l : Bool) (c : Config) (quot rem : List Bool)
    (tag : FactorDispatchMachine.Tag) (d : List Unit) (qs rs : List Bool) : Config :=
  { divWrite l (setRaw l c []) ⟨.done,[],c.divisor,[],rem,[],[],DivisionMachine.cleanInner⟩ with
    phase := if l then .reverseRaw false else .dispatch
    work := []
    factor := if l then .pending tag d (quot++qs) rs else .pending tag d qs (quot++rs) }

private theorem set_raw_self (l : Bool) (c : Config) : setRaw l c (raw l c)=c := by
  cases l <;> cases c <;> rfl

private theorem set_q_self (l : Bool) (c : Config) :
    setQuotient l c (divBank l c).quotient=c := by
  cases c with
  | mk p rl rr d dl dr w f => cases dl; cases dr; cases l <;> rfl

/-- Consumes one address word, reuses the actual divisor and routed
quotient banks, and retains the exact tail remainder physically. -/
theorem side_input {w x d' : ℕ} (hx : x<2^w) (hd₀ : 0<d') (hd : d'<2^w)
    (l : Bool) (c : Config) (tag : FactorDispatchMachine.Tag) (deg : List Unit) (qs rs : List Bool)
    (hp : c.phase=.reverseRaw l) (hraw : raw l c=bits w x)
    (hds : c.divisor=bits (w+1) d') (hdiv : divBank l c=DivisionMachine.start [] [])
    (hwork : c.work=[]) (hfac : c.factor=.pending tag deg qs rs) :
    ∃ k≤sidePrice w,
      run k c=sideEnd l c (bits w (x/d')) (bits (w+1) (x%d')) tag deg qs rs := by
  let xs := bits w x
  let qb := bits w (x/d')
  let rb := bits (w+1) (x%d')
  let ds := bits (w+1) d'
  let c1 := {setDividend l (setRaw l c []) xs.reverse with phase := .divide l}
  have e1 : run (2*w+1) c=c1 := by
    have e := reverse_raw l xs c
    have hr : setRaw l c xs=c := by
      change setRaw l c (bits w x)=c
      rw [←hraw,set_raw_self]
    have he : (divBank l c).dividend=[] := by rw [hdiv]; rfl
    rw [show xs.length=w from bits_length ..,hr,he,List.append_nil] at e
    cases c
    rw [←hp] at e
    exact e
  have hv : divView l c1=DivisionMachine.start xs.reverse ds := by
    cases l <;>
      simp_all [c1,divView,setRaw,divBank,setDividend,setDivBank,ds,DivisionMachine.start]
  have hb : (divBank l c1).divisor=[] := by
    cases l <;> simp_all [c1,setRaw,divBank,setDividend,setDivBank,DivisionMachine.start]
  let z : DivisionMachine.Config := ⟨.done,[],ds,qb,rb,[],[],DivisionMachine.cleanInner⟩
  have e := DivisionMachine.quotient_remainder_input_correct w d' hd₀ hd xs
  have hlen : xs.length=w := bits_length ..
  rw [hlen,show value xs=x from value_bits hx] at e
  obtain ⟨j,hj,ej⟩ := run_divide (DivisionMachine.divisionPrice (w+1) w) l c1 z rfl hb (by rw [hv]; exact e)
  let c2 := divWrite l c1 z
  let c3 := {c2 with phase := .reverseQ l}
  have e3 : run 1 c2=c3 := by cases l <;> rfl
  let c4 := {setQuotient l c2 [] with phase := .restoreQ l,work := qb.reverse}
  have e4 : run (2*w+1) c3=c4 := by
    have e' := reverse_quotient l qb c2
    have hqb : (divBank l c2).quotient=qb := by cases l <;> rfl
    have he : setQuotient l c2 qb=c2 := by rw [←hqb,set_q_self]
    have hw : c2.work=[] := by cases l <;> exact hwork
    rw [show qb.length=w from bits_length ..,he,hw,List.append_nil] at e'
    exact e'
  have e5 : run (2*w+1) c4=sideEnd l c qb rb tag deg qs rs := by
    let base := setQuotient l c2 []
    have e' := restore_quotient l qb.reverse base tag deg qs rs
    have hh : base.factor=c.factor := by cases l <;> rfl
    rw [List.length_reverse,show qb.length=w from bits_length ..,List.reverse_reverse] at e'
    have h' : {base with phase := .restoreQ l,work := qb.reverse,factor := .pending tag deg qs rs}=c4 := by
      rw [←hfac,←hh]
    rw [h'] at e'
    rw [e']
    cases l <;>
      simp [base,c2,c1,z,sideEnd,divWrite,setRaw,setDividend,setQuotient,setDivBank,divBank,ds,hds]
  refine ⟨(2*w+1)+j+1+(2*w+1)+(2*w+1),by unfold sidePrice; omega,?_⟩
  rw [run_add ((2*w+1)+j+1+(2*w+1)) (2*w+1),run_add ((2*w+1)+j+1) (2*w+1),
    run_add ((2*w+1)+j) 1,run_add (2*w+1) j,e1,ej]
  change run (2*w+1) (run (2*w+1) (run 1 c2))=_
  rw [e3,e4,e5]

end Patience.Orders.Query.RadixFactorHeadMachine
