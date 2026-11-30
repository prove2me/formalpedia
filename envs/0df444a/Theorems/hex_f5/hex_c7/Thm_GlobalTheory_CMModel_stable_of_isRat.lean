-- Prove2me | Theorems.hex_f5.hex_c7.Thm_GlobalTheory_CMModel_stable_of_isRat
-- name    : GlobalTheory.CMModel.stable_of_isRat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:55:24.387131+00:00
-- url     : https://prove2.me/theorems/f5c74b78-dac8-5b37-8afd-8c6a6a5d3367
-- title:
--   CMModel: stable of is Rat
-- statement:
--   The CMModel construction uses the stable of is Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DatumOfIsIntegersLattice.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DatumOfIsIntegersLattice.lean#L50-L52

import Mathlib
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped IntermediateField
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.stable_of_isRat {L : PeriodPair} {F : IntermediateField ℚ ℂ} {ι : Type} {T : ι → ℂ}
    (h : ∀ i, GlobalTheory.ConjPoint.IsRat L F (T i)) : Stable L F T := by sorry
