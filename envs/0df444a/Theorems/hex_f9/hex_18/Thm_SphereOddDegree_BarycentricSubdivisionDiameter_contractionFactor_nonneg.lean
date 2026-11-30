-- Prove2me | Theorems.hex_f9.hex_18.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_contractionFactor_nonneg
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.contractionFactor_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:53:31.104394+00:00
-- url     : https://prove2.me/theorems/f918d81e-4b6c-4e37-a080-952b3299b601
-- title:
--   Barycentric Subdivision Diameter: contraction Factor nonneg
-- statement:
--   The Barycentric Subdivision Diameter construction uses the contraction Factor nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L56-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L56-L58

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter

theorem SphereOddDegree.BarycentricSubdivisionDiameter.contractionFactor_nonneg (n : ℕ) : 0 ≤ contractionFactor n := by sorry
