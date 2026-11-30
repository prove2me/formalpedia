-- Prove2me | Theorems.hex_e8.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_support_degree_wedge
-- name    : Formalism.MainNotions.LemmaBAlt.support_degree_wedge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:26.321863+00:00
-- url     : https://prove2.me/theorems/e8a3054c-98c1-50fb-b937-dea30440ab94
-- title:
--   Lemma BAlt: support degree wedge
-- statement:
--   The Lemma BAlt construction uses the support degree wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L676-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L676-L681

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

theorem Formalism.MainNotions.LemmaBAlt.support_degree_wedge {P : Type*} [CommRing P] (x : Fin n → P) {K : Finset (Fin n) → P} {d : ℕ}
    (h : SupportDegree d K) : SupportDegree (d + 1) (wedgeR x K) := by sorry
