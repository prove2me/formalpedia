-- Prove2me | Theorems.hex_ff.hex_7a.Thm_Kyprianou_Ch05_uniformSplitTriangleFubiniV1
-- name    : Kyprianou.Ch05.uniformSplitTriangleFubiniV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:57:27.235056+00:00
-- url     : https://prove2.me/theorems/ff7a2bca-d4ae-4623-a16f-f6d550d757fa
-- title:
--   Finite-first-moment triangle integration admits Fubini reversal
-- statement:
--   Finite-first-moment triangle integration admits Fubini reversal
-- source:
--   Kyprianou (2006), Exercise 5.3, finite first moment and Fubini.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitTriangleFubiniV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ y in Ici (0 : Real), ∫ v in Ioi y, f (v-y,y) ∂Pi ∂volume) =
      ∫ v, ∫ y in Ico (0 : Real) v, f (v-y,y) ∂volume ∂Pi := by sorry
