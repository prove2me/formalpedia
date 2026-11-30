-- Prove2me | Theorems.hex_e1.hex_34.Thm_Formalism_MainNotions_flipOneThree_Pf_rde
-- name    : Formalism.MainNotions.flipOneThree.Pf.rde
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:56.641584+00:00
-- url     : https://prove2.me/theorems/e134d690-6c65-50de-8be6-2521d9f01b37
-- title:
--   Pf: rde
-- statement:
--   The Pf construction uses the rde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoHundredLeRadius.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TwoHundredLeRadius.lean#L87-L96

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.rde (CH CH1 N1 La La' k r : ℝ) (hCH1 : 0 ≤ CH1) (hCH : 2 * CH1 + 1 ≤ CH) (hN1 : 1 ≤ N1) (hLa : 1 ≤ La)
    (h2 : La' ≤ 2 * La) (hk : 0 < k) : CH1 * N1 * La' / k + r + 1 / k ≤ CH * N1 * La / k + r := by sorry
