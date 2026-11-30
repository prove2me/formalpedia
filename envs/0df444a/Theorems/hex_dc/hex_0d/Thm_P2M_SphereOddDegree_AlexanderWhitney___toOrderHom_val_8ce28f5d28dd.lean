-- Prove2me | Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
-- name    : P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:00.135238+00:00
-- url     : https://prove2.me/theorems/dc0d8755-b659-499b-91d7-9df8005aee80
-- title:
--   P2 M Sphere Odd Degree Alexander Whitney   to Order Hom val 8ce28f5d28dd: P2 M Sphere Odd Degree Alexander Whitney   to Order Hom val 8ce28f5d28dd
-- statement:
--   The vertex value of the face map `SimplexCategory.δ k` applied to a vertex `x`:
--   it deletes the `k`-th vertex, sending `x` to `x` if `x < k` and to `x + 1`
--   otherwise.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L78-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L78-L80

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ k).toOrderHom x : ℕ) = if x.val < k.val then x.val else x.val + 1 := by sorry

alias «SphereOddDegree».«AlexanderWhitney».«δ_toOrderHom_val» := P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
