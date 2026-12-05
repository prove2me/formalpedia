-- Prove2me | Theorems.hex_f4.hex_38.Thm_GlobalTheory_WeightedFormPos_radialBetaPos_of_xiExists
-- name    : GlobalTheory.WeightedFormPos.radialBetaPos_of_xiExists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:17.907358+00:00
-- url     : https://prove2.me/theorems/f4380304-922b-5833-a9a8-4cced26bad82
-- title:
--   Weighted Form Pos: radial Beta Pos of xi Exists
-- statement:
--   The Weighted Form Pos construction uses the radial Beta Pos of xi Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialBetaPosOfXiExists.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialBetaPosOfXiExists.lean#L11-L43

import Mathlib
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialBetaPosOfXiExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.WeightedFormPos
open Formalism.FourierDecayAlt.P.JCx2

theorem GlobalTheory.WeightedFormPos.radialBetaPos_of_xiExists (hXi : B.XiExists) : JC.RadialBetaPos := by sorry
