-- Prove2me | Theorems.hex_dc.hex_b8.Thm_Formalism_MainNotions_LemmaBAlt_exterior_sign_mem_filtration
-- name    : Formalism.MainNotions.LemmaBAlt.exterior_sign_mem_filtration
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:56.485323+00:00
-- url     : https://prove2.me/theorems/dcb86e2e-f461-513b-9f4c-2d0548a8e00b
-- title:
--   Lemma BAlt: exterior sign mem filtration
-- statement:
--   The Lemma BAlt construction uses the exterior sign mem filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L819-L823
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L819-L823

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
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)

theorem Formalism.MainNotions.LemmaBAlt.exterior_sign_mem_filtration {s : ℤ} {y : Q} (hy : y ∈ Fl.F s) (J : Finset (Fin n)) (m : Fin n) : exteriorSign Q J m * y ∈ Fl.F s := by sorry
