-- Prove2me | Theorems.hex_fc.hex_41.Thm_Formalism_MainNotions_LemmaBAlt_lemma_A3_of_word_bound
-- name    : Formalism.MainNotions.LemmaBAlt.lemma_A3_of_word_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:41.178183+00:00
-- url     : https://prove2.me/theorems/fc417ae2-3a3f-528a-ba5b-d2a0738d862a
-- title:
--   Lemma BAlt: lemma A3 of word bound
-- statement:
--   The Lemma BAlt construction uses the lemma A3 of word bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L374-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L374-L378

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.lemma_A3_of_word_bound (D : Formalism.BasicNotions.D7) (hW : WordValuationBounds) (hV : ValuationLemmaField D) (hB : AdmB D) : DefiniteRankOne D := by sorry
