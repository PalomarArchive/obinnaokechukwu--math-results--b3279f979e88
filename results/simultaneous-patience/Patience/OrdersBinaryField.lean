module
public import Patience.OrdersBinaryChooser

/-! # All field data gates, including comparison and subtraction of input words
Negation in F₃ swaps the two indicator rails. An explicit comparison of all
coefficient pairs and the output wire for every difference digit precede the
square circuit. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.Gates

def same {a : ℕ} (u v : Word a) := scan (· && ·) true
  (fun i => (eval (wire (u i) (v i)) eq,count eq)) (List.finRange a)

theorem same_spec {a : ℕ} (u v : Word a) :
    (same u v).1=decide (u=v) ∧ (same u v).2≤a*12 := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [same,scan_all,List.all_eq_true,eq_correct,funext_iff]
  · simpa [same,eq_price] using scan_bound (· && ·) true
      (fun i => (eval (wire (u i) (v i)) eq,count eq)) (List.finRange a) 11
      (fun _ _ => eq_price.le)

theorem neg_rails : ∀ x : K, (encode x).swap=encode (-x) := by decide

def difference {a : ℕ} (u v : Word a) : Word a :=
  let z := Vector.ofFn (fun i => decode (run add (u i) (decode (encode (v i)).swap)))
  fun i => z[i]

theorem difference_eq {a : ℕ} (u v : Word a) : difference u v=u-v := by
  funext i; simp [difference,neg_rails,add_correct,decode_encode,sub_eq_add_neg]

def fullField (a : ℕ) (x y : Option (Word a)) : Bool × ℕ :=
  let c := countedModulus a
  match c.1,x,y with
  | some m,some u,some v =>
    let test := same u v
    if test.1 then (false,c.2+test.2) else
      let b := squareRun m (difference u v)
      (b.1,c.2+test.2+a*price add+b.2)
  | _,_,_ => (true,c.2)

theorem fullField_spec (a : ℕ) (x y : Option (Word a)) :
    (fullField a x y).1=computedBit a x y ∧
    (fullField a x y).2≤ modulusBudget a+squareBudget a+30*a := by
  obtain ⟨hm,hm'⟩ := countedModulus_spec a
  cases he : (countedModulus a).1 with
  | none => simp [fullField,computedBit,he,←hm]; omega
  | some m =>
    cases x with
    | none => cases y <;> simp [fullField,computedBit,he,←hm,tableBit] <;> omega
    | some u =>
      cases y with
      | none => simp [fullField,computedBit,he,←hm,tableBit]; omega
      | some v =>
        obtain ⟨hv,hv'⟩ := same_spec u v
        have hs := (squareRun_spec m (u-v)).2
        change (squareRun m (u-v)).2≤squareBudget a at hs
        by_cases hh : u=v
        · subst v
          have hs0 : (same u u).1=true := hv.trans (by simp)
          simp [fullField,computedBit,he,←hm,hs0,tableBit]; omega
        · simp [fullField,computedBit,he,←hm,tableBit,hv,hh,difference_eq,add_price,(squareRun_spec _ _).1]
          omega

end Patience.Orders.FieldSearch.Gates

namespace Patience.Orders.Query
open FieldSearch Binary

def fullPaley (w j : ℕ) (i k : Fin (3^(2*j+1)+1)) : Bool × ℕ :=
  let a := 2*j+1
  let x := binaryDecode w a i; let y := binaryDecode w a k
  let z := Gates.fullField a x.1 y.1
  (z.1,x.2+y.2+z.2)

theorem fullPaley_spec (w j : ℕ) (hw : 3<2^w) (hQ : 3^(2*j+1)≤2^w) (i k : Fin (3^(2*j+1)+1)) :
    (fullPaley w j i k).1=paleyBit j i k ∧
      (fullPaley w j i k).2 ≤ 2*((2*j+1)*(w*(17*(w+1)+1)))+
        (Gates.modulusBudget (2*j+1)+Gates.squareBudget (2*j+1)+30*(2*j+1)) := by
  obtain ⟨hx,hx'⟩ := binaryDecode_spec hw hQ i
  obtain ⟨hy,hy'⟩ := binaryDecode_spec hw hQ k
  have h := Gates.fullField_spec _ (decodeWord _ i) (decodeWord _ k)
  simp only [fullPaley,hx,hy,h.1,paleyBit,true_and]
  omega

end Patience.Orders.Query
