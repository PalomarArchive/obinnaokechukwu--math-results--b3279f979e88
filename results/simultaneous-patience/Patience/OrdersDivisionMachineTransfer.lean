module
public import Patience.OrdersDivisionMachine

/-! # Physical stack transfers for one division digit -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionMachine

open ConditionalMachine (interleave)

theorem packPhase (xs ds : List Bool) (h : xs.length=ds.length) (high : Bool)
    (rest q save back : List Bool) (c : Inner) :
    run (5*xs.length+2) ⟨.packDiv,rest,ds,q,xs++[high],save,back,c⟩ =
      ⟨.packetRead,rest,[],q,[],ds.reverse++save,(interleave xs ds).reverse++back,c⟩ := by
  induction xs generalizing ds save back with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds => simp at h
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 5*(xs.length+1)+2=5+(5*xs.length+2) by omega,run_add]
      change run (5*xs.length+2) ⟨.packDiv,rest,ds,q,xs++[high],d::save,d::x::back,c⟩=_
      rw [ih ds h]
      simp [interleave,List.reverse_cons,List.append_assoc]

theorem packetPhase (xs rest q save : List Bool) (c : Inner) :
    run (2*xs.length+1) ⟨.packetRead,rest,[],q,[],save,xs,c⟩ =
      ⟨.divisorRead,rest,[],q,[],save,[],{c with input := xs.reverse++c.input}⟩ := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1)
      ⟨.packetRead,rest,[],q,[],save,bs,{c with input := b::c.input}⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem divisorPhase (xs rest q ds : List Bool) (c : Inner) :
    run (2*xs.length+1) ⟨.divisorRead,rest,ds,q,[],xs,[],c⟩ =
      ⟨.launch,rest,xs.reverse++ds,q,[],[],[],c⟩ := by
  induction xs generalizing ds with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.divisorRead,rest,b::ds,q,[],bs,[],c⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem payloadPhase (xs rest q ds back : List Bool) :
    run (2*xs.length+1) ⟨.payloadRead,rest,ds,q,[],[],back,{cleanInner with output := xs}⟩ =
      ⟨.remainderRead,rest,ds,q,[],[],xs.reverse++back,cleanInner⟩ := by
  induction xs generalizing back with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1)
      ⟨.payloadRead,rest,ds,q,[],[],b::back,{cleanInner with output := bs}⟩=_
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

theorem remainderPhase (xs rest q ds acc : List Bool) :
    run (2*xs.length+1) ⟨.remainderRead,rest,ds,q,acc,[],xs,cleanInner⟩ =
      digitState rest ds q (xs.reverse++acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,show 2*(bs.length+1)+1=2+(2*bs.length+1) by omega,run_add]
    change run (2*bs.length+1) ⟨.remainderRead,rest,ds,q,b::acc,[],bs,cleanInner⟩=_
    rw [ih]
    simp [digitState,List.reverse_cons,List.append_assoc]

end Patience.Orders.Binary.DivisionMachine
