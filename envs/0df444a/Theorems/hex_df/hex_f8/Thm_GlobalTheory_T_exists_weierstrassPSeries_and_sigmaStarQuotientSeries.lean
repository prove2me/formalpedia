-- Prove2me | Theorems.hex_df.hex_f8.Thm_GlobalTheory_T_exists_weierstrassPSeries_and_sigmaStarQuotientSeries
-- name    : GlobalTheory.T.exists_weierstrassPSeries_and_sigmaStarQuotientSeries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:31:58.63313+00:00
-- url     : https://prove2.me/theorems/dff842fb-ae36-5e82-b043-d4d8fa2ce6d8
-- title:
--   T: exists weierstrass PSeries and sigma Star Quotient Series
-- statement:
--   The T construction uses the exists weierstrass PSeries and sigma Star Quotient Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsWeierstrassPSeriesAndSigmaStarQuotientSeriStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsWeierstrassPSeriesAndSigmaStarQuotientSeriStatement.lean#L10-L11

import Mathlib
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeri
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_28.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeriStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_weierstrassPSeries_and_sigmaStarQuotientSeries : ∀ Λ : AddSubgroup ℂ, IsLat Λ → ∃ P : PowerSeries ℂ, IsWpSer (g2 Λ) (g3 Λ) P ∧ ∀ v, v ∉ Λ → PowerSeries.X ^ 2 * PowerSeries.mk (coef1 (sqTh Λ v)) = PowerSeries.mk (coef1 (sgStar Λ)) ^ 2 * lineSer P (wpF Λ v) := by sorry
