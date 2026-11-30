-- Prove2me | Theorems.hex_f4.hex_d4.Thm_GlobalTheory_OddThetaTranslate_half_not_mem
-- name    : GlobalTheory.OddThetaTranslate.half_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:05:24.459133+00:00
-- url     : https://prove2.me/theorems/f4d4df53-8c83-5fea-a233-e4eb3bb51b39
-- title:
--   Odd Theta Translate: half not mem
-- statement:
--   The Odd Theta Translate construction uses the half not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TranslateLevelFour.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TranslateLevelFour.lean#L39-L49

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_3e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLatticeStatement
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.OddThetaTranslate

theorem GlobalTheory.OddThetaTranslate.half_not_mem {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) :
    w₁ / 2 ∉ AddSubgroup.closure ({w₁, w₂} : Set ℂ) := by sorry
