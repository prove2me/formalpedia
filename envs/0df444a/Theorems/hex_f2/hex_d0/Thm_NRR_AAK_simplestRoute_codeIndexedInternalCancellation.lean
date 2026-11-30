-- Prove2me | Theorems.hex_f2.hex_d0.Thm_NRR_AAK_simplestRoute_codeIndexedInternalCancellation
-- name    : NRR.AAK.simplestRoute_codeIndexedInternalCancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:30.468067+00:00
-- url     : https://prove2.me/theorems/f2d0c94e-d6d5-5e0c-a189-d168e4092ec9
-- title:
--   AAK: simplest Route code Indexed Internal Cancellation
-- statement:
--   The finite source-sum cancellation step is unconditional at the explicit code level.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L253-L261
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L253-L261

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.AAK

theorem NRR.AAK.simplestRoute_codeIndexedInternalCancellation :
    ∀ {p : Nat} (hp : Nat.Prime p)
      (target : FoxNeuwirthOrderComplex.Simplex p (p - 2))
      (k : Fin ((p - 2) + 2)),
      k.1 < p - 1 →
      FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient hp target k = 0 := by sorry
