-- Prove2me | Theorems.hex_ef.hex_6e.Thm_Formalism_MainNotions_flipOneThree_Pf_lowa_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.lowa_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:11:20.215262+00:00
-- url     : https://prove2.me/theorems/ef6e7998-67e9-4fde-8cb4-beafa58a72a6
-- title:
--   Pf: lowa of
-- statement:
--   The Pf construction uses the lowa of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L235-L237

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

theorem Formalism.MainNotions.flipOneThree.Pf.lowa_of {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) : X.b' / 3 ≤ X.a := by sorry
