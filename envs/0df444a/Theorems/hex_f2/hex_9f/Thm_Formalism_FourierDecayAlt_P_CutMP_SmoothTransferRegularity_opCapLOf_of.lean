-- Prove2me | Theorems.hex_f2.hex_9f.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_opCapLOf_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.opCapLOf_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:22.66406+00:00
-- url     : https://prove2.me/theorems/f29f3312-3204-5adc-9778-496c1a1a4184
-- title:
--   Smooth Transfer Regularity: op Cap LOf of
-- statement:
--   The Smooth Transfer Regularity construction uses the op Cap LOf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpCapLOfOf.lean#L99-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpCapLOfOf.lean#L99-L123

import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.opCapLOf_of (hA : WFamApp) (hS : WFamSymb) (hT : TrRealLie) (hK : CkLevOn) : OpCapLOf := by sorry
