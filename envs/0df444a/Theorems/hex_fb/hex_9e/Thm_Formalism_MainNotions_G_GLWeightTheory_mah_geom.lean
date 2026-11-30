-- Prove2me | Theorems.hex_fb.hex_9e.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_geom
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_geom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:25.530143+00:00
-- url     : https://prove2.me/theorems/fb9efec9-a907-57b9-a1e6-aae90dd7c3e0
-- title:
--   GLWeight Theory: mah geom
-- statement:
--   The GLWeight Theory construction uses the mah geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L235-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L235-L240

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_geom (x : ℚ) (hx : 1 + x ≠ 0) (N : ℕ) :
    (1 + x)⁻¹ - 1 = ∑ i ∈ range (N + 1), (-x) ^ (i + 1) + (-x) ^ (N + 2) * (1 + x)⁻¹ := by sorry
