-- Prove2me | Theorems.hex_e3.hex_39.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_wR_rot
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.wR_rot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:24:13.040963+00:00
-- url     : https://prove2.me/theorems/e3394a40-b81b-5f19-b304-62891aea4b59
-- title:
--   RRMat: w R rot
-- statement:
--   The RRMat construction uses the w R rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRMatFrom.lean#L19-L22

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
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
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRMat.wR_rot (k : ℕ) (TT : ℝ) (ζ : ℂ) (φ : ℝ) :
    wR k TT (ζ * Complex.exp ((φ : ℂ) * Complex.I)) = wR k TT ζ := by sorry
