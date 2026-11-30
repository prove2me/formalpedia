-- Prove2me | Theorems.hex_dd.hex_8b.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_cast_simplex_apply
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.cast_simplex_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:53.119941+00:00
-- url     : https://prove2.me/theorems/dd8ba002-3e02-5134-bef8-361f0feb6764
-- title:
--   Maximal Flag Code: cast simplex apply
-- statement:
--   Evaluation of a dimension-cast simplex at a vertex index.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L180-L182
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L180-L182

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.cast_simplex_apply {a b : ℕ} (h : a = b) (s : Simplex p a) (i : Fin (b + 1)) :
    (Equiv.cast (congrArg (Simplex p) h) s) i = s (Fin.cast (by rw [h]) i) := by sorry
