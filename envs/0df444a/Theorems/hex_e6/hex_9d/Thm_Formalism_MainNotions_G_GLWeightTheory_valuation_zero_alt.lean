-- Prove2me | Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
-- name    : Formalism.MainNotions.G.GLWeightTheory.valuation_zero_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:04:45.795896+00:00
-- url     : https://prove2.me/theorems/e69d47e7-8c3f-4210-90ba-d611cb1c9dbf
-- title:
--   GLWeight Theory: valuation zero alt
-- statement:
--   The GLWeight Theory construction uses the valuation zero alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L94-L96

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.valuation_zero_alt (p : ℕ) : vK p (0 : KK O) = ⊤ := by sorry
