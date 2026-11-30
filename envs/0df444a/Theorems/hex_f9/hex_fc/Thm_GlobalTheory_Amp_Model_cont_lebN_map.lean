-- Prove2me | Theorems.hex_f9.hex_fc.Thm_GlobalTheory_Amp_Model_cont_lebN_map
-- name    : GlobalTheory.Amp.Model.cont_lebN_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:11:41.014479+00:00
-- url     : https://prove2.me/theorems/f9fcdec2-97b1-55a7-ba0e-bfcc840ff416
-- title:
--   Model: cont leb N map
-- statement:
--   The Model construction uses the cont leb N map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L295-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L295-L300

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Model
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal

theorem GlobalTheory.Amp.Model.cont_lebN_map (k r : ℕ) :
    Continuous fun q : (_root_.GlobalTheory.Amp.UT r → ℂ) × _root_.GlobalTheory.Amp.PPar k r =>
      (Matrix.of.symm (_root_.GlobalTheory.Amp.uEmb k r (_root_.GlobalTheory.Amp.upper q.1) *
        _root_.GlobalTheory.Amp.pOf k r q.2) : _root_.Formalism.QuantumDeterminants.Mt k r) := by sorry
