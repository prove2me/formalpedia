-- Prove2me | Theorems.hex_ea.hex_a5.Thm_Formalism_MainNotions_LemmaBAlt_totalContraction_mul_totalWedge
-- name    : Formalism.MainNotions.LemmaBAlt.totalContraction_mul_totalWedge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:15.919281+00:00
-- url     : https://prove2.me/theorems/eaa59be1-b078-55b7-b341-30604b673e84
-- title:
--   Lemma BAlt: total Contraction mul total Wedge
-- statement:
--   The Lemma BAlt construction uses the total Contraction mul total Wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L452-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L452-L456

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
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.totalContraction_mul_totalWedge (u v : Fin n → P) : totalContraction u * totalWedge v = (∑ m, u m * v m) • 1 - totalWedge v * totalContraction u := by sorry
