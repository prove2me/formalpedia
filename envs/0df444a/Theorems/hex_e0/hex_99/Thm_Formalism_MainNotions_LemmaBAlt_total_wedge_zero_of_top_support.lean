-- Prove2me | Theorems.hex_e0.hex_99.Thm_Formalism_MainNotions_LemmaBAlt_total_wedge_zero_of_top_support
-- name    : Formalism.MainNotions.LemmaBAlt.total_wedge_zero_of_top_support
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:17.825262+00:00
-- url     : https://prove2.me/theorems/e099cb50-2ab8-542c-bacb-971539c4a2f3
-- title:
--   Lemma BAlt: total wedge zero of top support
-- statement:
--   The Lemma BAlt construction uses the total wedge zero of top support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L784-L794
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L784-L794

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
variable {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.total_wedge_zero_of_top_support {P : Type*} [CommRing P] (v : Fin n → P) {K : Finset (Fin n) → P} (h : SupportDegree n K) :
    totalWedge v K = 0 := by sorry
