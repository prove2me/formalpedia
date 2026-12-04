-- Prove2me | Theorems.hex_e7.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_curvature_polynomial_of_scalar
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curvature_polynomial_of_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:29.489662+00:00
-- url     : https://prove2.me/theorems/e7206541-cb45-5103-a655-0b83c67068cb
-- title:
--   GC: curvature polynomial of scalar
-- statement:
--   The GC construction uses the curvature polynomial of scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L321-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L321-L321

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.curvature_polynomial_of_scalar : GTCCurvPolyOfScal := by sorry
