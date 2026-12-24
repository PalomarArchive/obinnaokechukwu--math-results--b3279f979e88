module
public import Patience.EqualizerVoting
/-! # Both voting rules certified by a single sign system -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Voting
variable {ι : Type*} [Fintype ι]

/-- A concrete integer majority representation is globally minimizing over
all integer weight vectors and all real quotas. -/
public structure Certified (w : ι → ℤ) : Prop where
  monotone : ∀ u v, (∀ i, u i=true → v i=true) → wins w u → wins w v
  selfDual : ∀ u, wins w u ↔ ¬wins w (fun i => !(u i))
  allPivotal : ∀ j, pivotal (wins w) j
  majority : quotaRep (wins w) w ((((∑ i,w i):ℤ):ℝ)/2)
  minimal : ∀ z Q, quotaRep (wins w) z Q →
    (∑ i,w i) ≤ ∑ i,z i ∧ ((∑ i,z i)=(∑ i,w i) → z=w)

public theorem certified_of_signed [Nonempty ι] [DecidableEq ι] (D : Matrix ι ι ℤ)
    (hd : ∀ i j, D i j=1 ∨ D i j= -1) (hdet : D.det ≠ 0) (X Y : ι → ℤ)
    (hx : ∀ i, 0<X i) (hy : ∀ i, 0<Y i) (hX : X ᵥ* D=1) (hY : D *ᵥ Y=1) : Certified Y :=
  ⟨monotone_wins Y (fun i => (hy i).le),self_dual D hd Y hY,
   all_pivotal D hd X Y (fun i => (hx i).le) hy hX hY,own_quota D hd Y (fun i => (hy i).le) hY,
   fun _ _ hz => minimum_unique D hd hdet X Y hx hX hY hz⟩

/-- Odd common weight, and each player certifies the other's actual
globally minimal representation with a unique minimizer. -/
public theorem certified_pair [Nonempty ι] [DecidableEq ι] (D : Matrix ι ι ℤ)
    (hd : ∀ i j, D i j=1 ∨ D i j= -1) (hdet : D.det ≠ 0) (X Y : ι → ℤ)
    (hx : ∀ i, 0<X i) (hy : ∀ i, 0<Y i) (hX : X ᵥ* D=1) (hY : D *ᵥ Y=1) :
    Certified X ∧ Certified Y ∧ (∑ i,X i)=(∑ i,Y i) ∧ Odd (∑ i,Y i) := by
  have htX : Dᵀ *ᵥ X=1 := by rwa [mulVec_transpose]
  have htY : Y ᵥ* Dᵀ=1 := by rwa [vecMul_transpose]
  have hsum : (∑ i,X i)=(∑ i,Y i) := by
    calc _ = X ⬝ᵥ (D *ᵥ Y) := by rw [hY,dotProduct_one]
         _ = _ := by rw [dotProduct_mulVec,hX,one_dotProduct]
  refine ⟨certified_of_signed Dᵀ (fun i j => hd j i) (by simpa using hdet) Y X hy hx htY htX,
    certified_of_signed D hd hdet X Y hx hy hX hY,hsum,?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hrow := (score_rowBits D hd Y i).trans (congrFun hY i)
  change 2*yesWeight Y (rowBits D i) - (∑ i,Y i)=1 at hrow
  exact ⟨yesWeight Y (rowBits D i)-1,by omega⟩

end Patience.Voting
