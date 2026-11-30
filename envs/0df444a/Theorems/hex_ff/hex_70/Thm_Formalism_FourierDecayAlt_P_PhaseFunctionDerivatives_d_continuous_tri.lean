-- Prove2me | Theorems.hex_ff.hex_70.Thm_Formalism_FourierDecayAlt_P_PhaseFunctionDerivatives_d_continuous_tri
-- name    : Formalism.FourierDecayAlt.P.PhaseFunctionDerivatives.d_continuous_tri
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:30:25.854164+00:00
-- url     : https://prove2.me/theorems/ff70b748-5bd5-46fd-a0a8-874ddda3b500
-- title:
--   Phase Function Derivatives: d continuous tri
-- statement:
--   The Phase Function Derivatives construction uses the d continuous tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PhaseFunctionDerivatives.lean#L549-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PhaseFunctionDerivatives.lean#L549-L552

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PhaseFunctionDerivatives
open Formalism.FourierDecayAlt.G

theorem Formalism.FourierDecayAlt.P.PhaseFunctionDerivatives.d_continuous_tri (m : ℕ) (x : Fin (m + 1) → ℂ) :
    Continuous (fun y : UT (m + 2) → ℂ => triXY x y) := by sorry
