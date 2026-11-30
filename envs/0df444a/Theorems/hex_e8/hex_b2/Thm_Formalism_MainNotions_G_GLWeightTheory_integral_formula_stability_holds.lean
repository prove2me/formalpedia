-- Prove2me | Theorems.hex_e8.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_formula_stability_holds
-- name    : Formalism.MainNotions.G.GLWeightTheory.integral_formula_stability_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:03.189386+00:00
-- url     : https://prove2.me/theorems/e8b20eb1-f04f-4af9-b382-a362347f22d3
-- title:
--   GLWeight Theory: integral formula stability holds
-- statement:
--   The GLWeight Theory construction uses the integral formula stability holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerMonomialExpansion.lean#L51-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerMonomialExpansion.lean#L51-L77

import Definitions.hex_13.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
import Definitions.hex_55.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerMonomialExpansion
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

theorem Formalism.MainNotions.G.GLWeightTheory.integral_formula_stability_holds {p : ℕ} (hp : p.Prime) (hV : ValuationProperties p O) : PolynomialIntegralFormPreservesLattices p O := by sorry
