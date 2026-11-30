-- Prove2me | Theorems.hex_e2.hex_46.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_contractionFactor_lt_one
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.contractionFactor_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:36:37.099737+00:00
-- url     : https://prove2.me/theorems/e246026a-1566-567c-8166-da2e2aa7deff
-- title:
--   Barycentric Subdivision Diameter: contraction Factor lt one
-- statement:
--   The Barycentric Subdivision Diameter construction uses the contraction Factor lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L60-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L60-L63

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter

theorem SphereOddDegree.BarycentricSubdivisionDiameter.contractionFactor_lt_one (n : ℕ) : contractionFactor n < 1 := by sorry
