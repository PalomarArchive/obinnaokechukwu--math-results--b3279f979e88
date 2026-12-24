module
public import Patience.OrdersTensorStream

/-! # Exact prepared record, suffix stream, and cost -/
@[expose] public section
namespace Patience.Orders.Query.TensorStreamMachine

open Patience.Orders.Binary

theorem degree_transfer (t : FactorDispatchMachine.Tag) (ds out : List Unit)
    (suffix : List Symbol) (divisor : List Bool) :
    run (2*ds.length) ⟨.readDegree t,ds.map (fun _ => .tick)++suffix,out,divisor⟩ =
      ⟨.readDegree t,suffix,ds.reverse++out,divisor⟩ := by
  induction ds generalizing out with
  | nil => rfl
  | cons a ds ih =>
    cases a
    rw [List.length_cons,show 2*(ds.length+1)=2+2*ds.length by omega,run_add]
    simp only [List.map_cons,List.cons_append,run,step]
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem word_transfer (t : FactorDispatchMachine.Tag) (ds out : List Bool)
    (suffix : List Symbol) (degree : List Unit) :
    run (2*ds.length) ⟨.readWord t,ds.map .digit++suffix,degree,out⟩ =
      ⟨.readWord t,suffix,degree,ds.reverse++out⟩ := by
  induction ds generalizing out with
  | nil => rfl
  | cons b ds ih =>
    rw [List.length_cons,show 2*(ds.length+1)=2+2*ds.length by omega,run_add]
    simp only [List.map_cons,List.cons_append,run,step]
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem prepared_record (w : ℕ) (f : Factor) (fs : List Factor) :
    run (transferPrice w f) (start (prepared w (f::fs))) =
      ⟨.ready (FactorDispatchMachine.tag f),prepared w fs,FactorDispatchMachine.degree f,
        bits (w+1) (width fs)⟩ := by
  let t := FactorDispatchMachine.tag f
  let deg := FactorDispatchMachine.degree f
  let d := bits (w+1) (width fs)
  let tl := prepared w fs
  have hlen : d.reverse.length=w+1 := by simp only [List.length_reverse,d,bits_length]
  have hdeg : deg.reverse=deg := by
    cases f <;> simp [deg,FactorDispatchMachine.degree]
  have hs : start (prepared w (f::fs)) =
      ⟨.readTag,.tag t :: (deg.map (fun _ => .tick) ++
        (.degreeEnd :: (d.reverse.map .digit ++ .wordEnd::tl))),[],[]⟩ := by
    simp [start,prepared,record,t,deg,d,tl,List.append_assoc]
  have h1 : run 1 (start (prepared w (f::fs))) =
      ⟨.readDegree t,deg.map (fun _ => .tick) ++
        (.degreeEnd :: (d.reverse.map .digit ++ .wordEnd::tl)),[],[]⟩ := by
    rw [hs]
    rfl
  have h2 := degree_transfer t deg [] (.degreeEnd :: (d.reverse.map .digit ++ .wordEnd::tl)) []
  rw [hdeg,List.append_nil] at h2
  have h3 : run 1 ⟨.readDegree t,.degreeEnd :: (d.reverse.map .digit ++ .wordEnd::tl),deg,[]⟩ =
      ⟨.readWord t,d.reverse.map .digit ++ .wordEnd::tl,deg,[]⟩ := rfl
  have h4 := word_transfer t d.reverse [] (.wordEnd::tl) deg
  rw [hlen,List.reverse_reverse,List.append_nil] at h4
  have h5 : run 1 ⟨.readWord t,.wordEnd::tl,deg,d⟩=⟨.ready t,tl,deg,d⟩ := rfl
  have hp : transferPrice w f=1+2*deg.length+1+2*(w+1)+1 := by
    unfold transferPrice
    dsimp only [deg]
    omega
  rw [hp,run_add (1+2*deg.length+1+2*(w+1)) 1,run_add (1+2*deg.length+1) (2*(w+1)),
    run_add (1+2*deg.length) 1,run_add 1 (2*deg.length),h1,h2,h3,h4,h5]

theorem prepared_empty (w : ℕ) : run 1 (start (prepared w []))=⟨.exhausted,[],[],[]⟩ := rfl

end Patience.Orders.Query.TensorStreamMachine
