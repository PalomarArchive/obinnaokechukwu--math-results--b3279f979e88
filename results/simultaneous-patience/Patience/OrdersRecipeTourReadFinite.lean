module
public import Patience.OrdersRecipeTourFirstReadTM2
public import Patience.OrdersRecipeRawGeometryFinite

/-! # Finite controls for the literal first-read stack machine. -/
@[expose] public section
namespace Patience.Orders.Query
open Patience.Orders.Binary
noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for RecipeTourEqualityTM2.Phase
deriving instance Fintype for RecipeTourIncrementTM2.Phase
deriving instance Fintype for RecipeTourColumnTM2.Phase
deriving instance Fintype for RecipeTourFirstTM2.Phase
deriving instance Fintype for RecipeTourFirstReadTM2.Phase
end
end Patience.Orders.Query
