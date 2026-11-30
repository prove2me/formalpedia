-- Prove2me | Theorems.hex_f1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_eq_of_fraction
-- name    : Formalism.MainNotions.G.GLWeightTheory.valuation_eq_of_fraction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:10:35.773552+00:00
-- url     : https://prove2.me/theorems/f14a6e96-21fe-4966-984a-166206555463
-- title:
--   GLWeight Theory: valuation eq of fraction
-- statement:
--   The GLWeight Theory construction uses the valuation eq of fraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L98-L102

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.GLWeightTheory.valuation_eq_of_fraction (p : ℕ) (x : KK O) (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x * algebraMap O (KK O) b = algebraMap O (KK O) a) :
    vK p x = (((((dvrOrderNat a : ℤ) - (dvrOrderNat b : ℤ) : ℤ) : ℚ) / (ramE p O : ℚ) : ℚ) : WithTop ℚ) := by sorry
