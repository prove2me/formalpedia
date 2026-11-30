-- Prove2me | Theorems.hex_dc.hex_1e.Thm_GlobalTheory_ThetaParam_atU_sg
-- name    : GlobalTheory.ThetaParam.atU_sg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:32:08.693996+00:00
-- url     : https://prove2.me/theorems/dc1ecce5-b9b3-54cc-baf4-058c1b6a4875
-- title:
--   Theta Param: at U sg
-- statement:
--   The Theta Param construction uses the at U sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L226-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L226-L235

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaParam
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaParam.atU_sg (g : GL3Theta.G1 p) (h0 : sgStar g.abelian₂ 0 = 0) :
    g.atU (sgStar g.abelian₂) =
      C (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * X * ePhi1 g.lam g.abelian₂ g.C g.wq := by sorry
