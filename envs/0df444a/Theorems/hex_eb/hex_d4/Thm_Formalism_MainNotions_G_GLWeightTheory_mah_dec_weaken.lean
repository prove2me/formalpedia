-- Prove2me | Theorems.hex_eb.hex_d4.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_weaken
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_dec_weaken
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:52:07.05385+00:00
-- url     : https://prove2.me/theorems/ebd4b0f2-b342-4fa5-be3b-5a7e8ce1fecc
-- title:
--   GLWeight Theory: mah dec weaken
-- statement:
--   The GLWeight Theory construction uses the mah dec weaken property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L130-L135

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.mah_dec_weaken {p : ℕ} {θ θ' s s' : ℝ} {f : ℕ → ℚ} (h : Dec p θ s f) (h1 : θ' ≤ θ) (h2 : s' ≤ s) :
    Dec p θ' s' f := by sorry
