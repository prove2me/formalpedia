-- Prove2me | Theorems.hex_e3.hex_b7.Thm_NRR_FoxNeuwirthOrderComplex_AffinePrismObstruction_Transgression_zeroCount_eq
-- name    : NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression.zeroCount_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:54.096789+00:00
-- url     : https://prove2.me/theorems/e3b724a0-e59c-5b56-9284-f51a0dda6cb0
-- title:
--   Transgression: zero Count eq
-- statement:
--   An affine prism preserves the positive orbit count.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L258-L264
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L258-L264

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_69.hex_c7.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_eq

set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction
open CoordinateAffineVertexMap
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression

theorem NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression.zeroCount_eq
    {hp : Nat.Prime p}
    {F₀ F₁ : CoordinateAffineVertexMap p}
    (H : Transgression hp F₀ F₁) :
    (PrimeOrbitCycle.orbitCycle hp).zeroCount (positiveIndex hp F₀) =
      (PrimeOrbitCycle.orbitCycle hp).zeroCount (positiveIndex hp F₁) := by sorry
