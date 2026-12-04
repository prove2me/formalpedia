-- Prove2me | Theorems.hex_f5.hex_97.Thm_GlobalTheory_LargeSplitPrime_exists_splitsCompl
-- name    : GlobalTheory.LargeSplitPrime.exists_splitsCompl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:25:44.35708+00:00
-- url     : https://prove2.me/theorems/f5972611-75c7-5e89-9a80-948646e23a2d
-- title:
--   Large Split Prime: exists splits Compl
-- statement:
--   The Large Split Prime construction uses the exists splits Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDegreeOneAvoiding.lean#L38-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDegreeOneAvoiding.lean#L38-L76

import Mathlib
import Definitions.hex_c4.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SArith
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsGoodSplitPrimeCmField
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDegreeOneAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory GlobalTheory.LargeSplitPrime

theorem GlobalTheory.LargeSplitPrime.exists_splitsCompl (E : Type) [Field E] [NumberField E] (m : ℕ) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ Formalism.MainNotions.S.SplitsCompl E p := by sorry
