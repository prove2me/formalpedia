-- Prove2me | Theorems.hex_f4.hex_75.Thm_Formalism_FourierDecayAlt_P_pullback_right_action
-- name    : Formalism.FourierDecayAlt.P.pullback_right_action
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:50.5171+00:00
-- url     : https://prove2.me/theorems/f475380c-fe95-52ff-9bbb-84cd87e1d09e
-- title:
--   P: pullback right action
-- statement:
--   The P construction uses the pullback right action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbRight2.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbRight2.lean#L32-L38

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_00.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbRight2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open CutEX

theorem Formalism.FourierDecayAlt.P.pullback_right_action : CutEX.PbRight := by sorry
