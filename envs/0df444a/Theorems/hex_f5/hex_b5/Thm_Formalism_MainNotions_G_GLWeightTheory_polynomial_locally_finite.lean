-- Prove2me | Theorems.hex_f5.hex_b5.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_locally_finite
-- name    : Formalism.MainNotions.G.GLWeightTheory.polynomial_locally_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:53.429923+00:00
-- url     : https://prove2.me/theorems/f5b54681-90d2-5c1c-98de-4a521ee2ac6e
-- title:
--   GLWeight Theory: polynomial locally finite
-- statement:
--   The GLWeight Theory construction uses the polynomial locally finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean#L115-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean#L115-L128

import Definitions.hex_2c.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialOperatorsGlRelations
import Definitions.hex_d2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MonomialsAreWeightVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.polynomial_locally_finite : PolynomialLocallyFinite := by sorry
