-- Prove2me | Theorems.hex_f1.hex_5a.Thm_Kyprianou_Ch05_uniformSplitTriangleMassV1
-- name    : Kyprianou.Ch05.uniformSplitTriangleMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:31.252296+00:00
-- url     : https://prove2.me/theorems/f15a02ca-b211-40eb-a704-5ddb92f8f63f
-- title:
--   Finite first moment bounds the product mass of the split triangle
-- statement:
--   Finite first moment bounds the product mass of the split triangle
-- source:
--   Kyprianou (2006), Exercise 5.3.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitTriangleMassV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤) :
    (Pi.prod volume) {p : Real × Real | 0 ≤ p.2 ∧ p.2 < p.1} < ⊤ := by sorry
