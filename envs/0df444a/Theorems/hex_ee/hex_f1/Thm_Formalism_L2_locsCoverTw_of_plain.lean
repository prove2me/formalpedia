-- Prove2me | Theorems.hex_ee.hex_f1.Thm_Formalism_L2_locsCoverTw_of_plain
-- name    : Formalism.L2.locsCoverTw_of_plain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:46:30.306212+00:00
-- url     : https://prove2.me/theorems/eef1bfa9-8b99-58a1-a240-8f59a2d44ed0
-- title:
--   L2: locs Cover Tw of plain
-- statement:
--   The L2 construction uses the locs Cover Tw of plain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverFP.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverFP.lean#L8-L10

import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_3e.hex_75.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
import Definitions.hex_a0.hex_12.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverFP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.L2

theorem Formalism.L2.locsCoverTw_of_plain {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (hP : HeckeStdPlain) (HT : HeckeTied D M)
    (hex : SplitEx D) : Formalism.MainNotions.N.LocsCoverTw D := by sorry
