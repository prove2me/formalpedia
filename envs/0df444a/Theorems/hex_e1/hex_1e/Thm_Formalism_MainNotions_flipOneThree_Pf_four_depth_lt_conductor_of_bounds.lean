-- Prove2me | Theorems.hex_e1.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_four_depth_lt_conductor_of_bounds
-- name    : Formalism.MainNotions.flipOneThree.Pf.four_depth_lt_conductor_of_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:03:50.524972+00:00
-- url     : https://prove2.me/theorems/e11e1432-31fc-5419-9546-590eab59e9f7
-- title:
--   Pf: four depth lt conductor of bounds
-- statement:
--   The Pf construction uses the four depth lt conductor of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L175-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L175-L185

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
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

theorem Formalism.MainNotions.flipOneThree.Pf.four_depth_lt_conductor_of_bounds {K : Cst} {X : Dat} (hd : 2 * X.D1 K + X.N * X.kap1c ≤ X.Dp) (hc : 8 * (X.Dp + 1) ≤ X.cStar) :
    4 * X.D1 K < X.c4 := by sorry
