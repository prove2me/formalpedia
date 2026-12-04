-- Prove2me | Theorems.hex_df.hex_e7.Thm_GlobalTheory_FrobStick_SubstLog_cc_lg
-- name    : GlobalTheory.FrobStick.SubstLog.cc_lg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:55:35.347833+00:00
-- url     : https://prove2.me/theorems/dfe7ce49-d306-5551-9bbe-de00c43a7a41
-- title:
--   Subst Log: cc lg
-- statement:
--   The Subst Log construction uses the cc lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusStickelbergerDefectSubstFormalGroupLog.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusStickelbergerDefectSubstFormalGroupLog.lean#L20-L22

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColA
import Definitions.hex_da.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerDefectSubstFormalGroupLog
import Theorems.hex_40.hex_45.Thm_PI_FglTriFactor_Wk_cc_lg
import Theorems.hex_9d.hex_84.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_cc_lg
import Theorems.hex_d5.hex_e2.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_lg
import Theorems.hex_05.hex_2c.Thm_PI_UnitaryGroupMassFormula_SDiffGram_cc_lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.FrobStick GlobalTheory.FrobStick.SubstLog
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FrobStick.SubstLog.cc_lg (g : GL3Theta.G1 p) {x : MvPowerSeries (Fin 3) ℂ_[p]} (hx : MvPowerSeries.constantCoeff x = 0) :
    MvPowerSeries.constantCoeff (g.lg x) = 0 := by sorry
