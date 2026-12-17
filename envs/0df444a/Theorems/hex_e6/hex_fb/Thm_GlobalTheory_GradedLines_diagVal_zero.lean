-- Prove2me | Theorems.hex_e6.hex_fb.Thm_GlobalTheory_GradedLines_diagVal_zero
-- name    : GlobalTheory.GradedLines.diagVal_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:38:08.555477+00:00
-- url     : https://prove2.me/theorems/e6fbde99-8458-5c04-96a6-2f83269552fd
-- title:
--   Graded Lines: diag Val zero
-- statement:
--   The Graded Lines construction uses the diag Val zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionStatementHolds.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionStatementHolds.lean#L31-L31

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatementStatement
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneSkewConjStatement
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanishStatement
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormulaStatement
import Definitions.hex_ed.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormulaStatement
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvatureStatement
import Definitions.hex_2d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagWeightGramCurvatureStatement
import Definitions.hex_d0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVanishOnFiberTangentStatement
import Definitions.hex_b6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExistsStatement
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSumStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositiveStatement
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvatureStatement
import Definitions.hex_4c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLines
variable {V : Type*}

theorem GlobalTheory.GradedLines.diagVal_zero (ξ : V) : diagVal (fun _ _ => (0 : ℂ)) ξ = 0 := by sorry
