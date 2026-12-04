-- Prove2me | Theorems.hex_e8.hex_f3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniReduction_leftFubini_of_core
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniReduction.leftFubini_of_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:54:54.795703+00:00
-- url     : https://prove2.me/theorems/e8f339bc-057e-59ad-b9e7-96afc5426c0a
-- title:
--   Left Fubini Reduction: left Fubini of core
-- statement:
--   The Left Fubini Reduction construction uses the left Fubini of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftFubiniOfCore.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftFubiniOfCore.lean#L15-L40

import Definitions.hex_cb.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoreLF
import Definitions.hex_50.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroPointOver
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_54.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniReduction
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.LeftFubiniReduction.leftFubini_of_core (hC : LeftFubiniLemmas.CoreLF) : LeftFubiniLemmas.LeftFubini := by sorry
