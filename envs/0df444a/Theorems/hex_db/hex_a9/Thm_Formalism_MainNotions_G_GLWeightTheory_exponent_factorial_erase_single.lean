-- Prove2me | Theorems.hex_db.hex_a9.Thm_Formalism_MainNotions_G_GLWeightTheory_exponent_factorial_erase_single
-- name    : Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_erase_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:38:46.976528+00:00
-- url     : https://prove2.me/theorems/dba9d66b-27f0-53a1-9961-12a045187e39
-- title:
--   GLWeight Theory: exponent factorial erase single
-- statement:
--   The GLWeight Theory construction uses the exponent factorial erase single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L89-L95

import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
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
variable {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.exponent_factorial_erase_single (m : σ →₀ ℕ) (v : σ) (j : ℕ) :
    expFact (m.erase v + Finsupp.single v j) = expFact (m.erase v) * j.factorial := by sorry
