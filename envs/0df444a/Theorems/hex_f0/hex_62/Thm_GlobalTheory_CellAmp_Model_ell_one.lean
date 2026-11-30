-- Prove2me | Theorems.hex_f0.hex_62.Thm_GlobalTheory_CellAmp_Model_ell_one
-- name    : GlobalTheory.CellAmp.Model.ell_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:19:01.483051+00:00
-- url     : https://prove2.me/theorems/f062e04b-c7a7-5842-a66d-d6fbfbbb74bd
-- title:
--   Model: ell one
-- statement:
--   The Model construction uses the ell one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L60-L69

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellAmp GlobalTheory.CellAmp.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal

theorem GlobalTheory.CellAmp.Model.ell_one (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (hz : _root_.Formalism.QuantumDeterminants.inWb k r z) : _root_.Formalism.QuantumDeterminants.ell k r z 1 = 0 := by sorry
