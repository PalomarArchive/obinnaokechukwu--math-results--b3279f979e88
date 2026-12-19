module

public import AdderBounds.Signs

@[expose] public section

/-! # Split the sender books and prove product-support injection -/

noncomputable section
open Finset Real Function
namespace AdderBounds.Bin
variable {n l m : ℕ}
def Separate (G : Group l n) (H : Group m n) :=
  ∀ (s : Signs l) (t : Signs m),
    Injective (G.read s) ∧ Injective (H.read t) ∧
    Set.InjOn (letterMap join) ((G.input s).support (H.input t))

namespace Group
variable (G : Group (l+m) n)
def first : Group l n :=
  ⟨fun i => G.books (Fin.castAdd m i),fun _ => G.inhabited _⟩
def last : Group m n :=
  ⟨fun i => G.books (Fin.natAdd l i),fun _ => G.inhabited _⟩
def pack (x : Message G.first.books) (y : Message G.last.books) : Message G.books :=
  Fin.addCases (motive:=fun k => ↥(G.books k)) x y

theorem pack_left (x : Message G.first.books) (y : Message G.last.books) (i : Fin l) :
    G.pack x y (Fin.castAdd m i) = x i :=
  Fin.addCases_left (motive:=fun k => ↥(G.books k)) (left:=x) (right:=y) i

theorem pack_right (x : Message G.first.books) (y : Message G.last.books) (i : Fin m) :
    G.pack x y (Fin.natAdd l i) = y i :=
  Fin.addCases_right (motive:=fun k => ↥(G.books k)) (left:=x) (right:=y) i

theorem pack_inj {x x' : Message G.first.books} {y y' : Message G.last.books}
    (h : G.pack x y = G.pack x' y') : x=x' ∧ y=y' := by
  constructor
  · funext i
    exact ((G.pack_left x y i).symm.trans (congrFun h (Fin.castAdd m i))).trans (G.pack_left x' y' i)
  · funext i
    exact ((G.pack_right x y i).symm.trans (congrFun h (Fin.natAdd l i))).trans (G.pack_right x' y' i)

theorem pack_sum (s : Signs l) (t : Signs m) (x : Message G.first.books)
    (y : Message G.last.books) :
    G.read (Fin.append s t) (G.pack x y) =
      letterMap join (G.first.read s x,G.last.read t y) := by
  funext i
  apply Fin.ext
  simp only [read,letterMap,join,count,Fin.append,pack_left,pack_right,Fin.sum_univ_add,
    Fin.addCases_left,Fin.addCases_right]

theorem separation (hi : Injective (output G.books)) : Separate G.first G.last := by
  intro s t
  have hp (x x' : Message G.first.books) (y y' : Message G.last.books)
      (h : letterMap join (G.first.read s x,G.last.read t y) =
        letterMap join (G.first.read s x',G.last.read t y')) : x=x' ∧ y=y' :=
    G.pack_inj (signed G hi (Fin.append s t)
      ((G.pack_sum s t x y).trans (h.trans (G.pack_sum s t x' y').symm)))
  refine ⟨?_,?_,?_⟩
  · intro x x' h
    let y : Message G.last.books := Classical.arbitrary _
    exact (hp x x' y y (by rw [h])).1
  · intro y y' h
    let x : Message G.first.books := Classical.arbitrary _
    exact (hp x x y y' (by rw [h])).2
  · rintro ⟨u,v⟩ ⟨hu,hv⟩ ⟨u',v'⟩ ⟨hu',hv'⟩ he
    obtain ⟨x,rfl⟩ := Law.push_pos (Law.uniform _) (G.first.read s) (b:=u) hu
    obtain ⟨x',rfl⟩ := Law.push_pos (Law.uniform _) (G.first.read s) (b:=u') hu'
    obtain ⟨y,rfl⟩ := Law.push_pos (Law.uniform _) (G.last.read t) (b:=v) hv
    obtain ⟨y',rfl⟩ := Law.push_pos (Law.uniform _) (G.last.read t) (b:=v') hv'
    obtain ⟨rfl,rfl⟩ := hp x x' y y' he
    rfl
end Group

theorem split (A : Books (l+m) n) (he : ZeroError A) :
    ∃ G : Group l n, ∃ H : Group m n, Separate G H ∧ rate A = (G.total + H.total)/n := by
  let X : Group (l+m) n := ⟨A,he.1⟩
  refine ⟨X.first,X.last,X.separation he.2,?_⟩
  rw [rate,Fin.sum_univ_add]
  rfl

end AdderBounds.Bin
