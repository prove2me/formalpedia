-- Prove2me | Theorems.hex_f9.hex_2c.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_good_iff
-- name    : Formalism.MainNotions.G.GLWeightTheory.pie_good_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:45:02.856476+00:00
-- url     : https://prove2.me/theorems/f92ceb5c-2157-5ac6-871b-6945e7680070
-- title:
--   GLWeight Theory: pie good iff
-- statement:
--   The GLWeight Theory construction uses the pie good iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L284-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean#L284-L296

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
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

theorem Formalism.MainNotions.G.GLWeightTheory.pie_good_iff {n : ℕ} (lam mu : Fin n → ℕ) :
    ¬ (pie_B lam mu).Nonempty ↔ ∀ i j : Fin n, i.val + 1 = j.val → mu j ≤ lam i := by sorry
