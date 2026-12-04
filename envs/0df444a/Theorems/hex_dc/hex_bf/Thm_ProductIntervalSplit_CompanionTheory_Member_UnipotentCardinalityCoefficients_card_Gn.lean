-- Prove2me | Theorems.hex_dc.hex_bf.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_card_Gn
-- name    : ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients.card_Gn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:59.722032+00:00
-- url     : https://prove2.me/theorems/dcbf30ac-202a-518e-b4b3-498ee9ccdfed
-- title:
--   Unipotent Cardinality Coefficients: card Gn
-- statement:
--   The Unipotent Cardinality Coefficients construction uses the card Gn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightSquarefreeLabelGelfandG.lean#L202-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightSquarefreeLabelGelfandG.lean#L202-L204

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_84.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegree
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_01.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightSquarefreeLabelGelfandG
import Theorems.hex_9e.hex_ff.Thm_GlobalTheory_GLq_GGDeg_card_Gn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ProductIntervalSplit
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open ProductIntervalSplit.CompanionTheory ProductIntervalSplit.CompanionTheory.Member ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients
variable {g : ℕ} [Fact g.Prime]

theorem ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients.card_Gn (n : ℕ) : (Fintype.card (Gn g n) : ℂ) =
    (g : ℂ) ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, ((g : ℂ) ^ i - 1) := by sorry
