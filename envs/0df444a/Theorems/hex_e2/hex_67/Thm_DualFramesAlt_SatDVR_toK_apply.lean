-- Prove2me | Theorems.hex_e2.hex_67.Thm_DualFramesAlt_SatDVR_toK_apply
-- name    : DualFramesAlt.SatDVR.toK_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:58.493118+00:00
-- url     : https://prove2.me/theorems/e2675489-9236-4923-bcd7-96a1742d796c
-- title:
--   Sat DVR: to K apply
-- statement:
--   The Sat DVR construction uses the to K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L14-L14

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}

theorem DualFramesAlt.SatDVR.toK_apply (x : Fin r → O) (i : Fin r) : toK O K r x i = algebraMap O K (x i) := by sorry
