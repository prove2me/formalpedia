-- Prove2me | Theorems.hex_fc.hex_0a.Thm_UpperTheory_sum_der
-- name    : UpperTheory.sum_der
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:12:41.508631+00:00
-- url     : https://prove2.me/theorems/fc0aad00-d95c-5886-a23c-754365b76b6f
-- title:
--   Upper Theory: sum der
-- statement:
--   The Upper Theory construction uses the sum der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/SumDer.lean#L113-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/SumDer.lean#L113-L160

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_1b.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_AdmissibleFunctionClassClosureProperties
import Definitions.hex_0e.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_QuadraticFormGradientFormula
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
import Definitions.hex_4a.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_MomentBoundOfPointwiseMoments
import Mathlib.Analysis.Calculus.SmoothSeries
import Definitions.hex_d2.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SumDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor

theorem UpperTheory.sum_der :
    SumDer := by sorry
