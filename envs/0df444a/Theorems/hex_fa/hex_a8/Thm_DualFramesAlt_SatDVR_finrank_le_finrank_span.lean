-- Prove2me | Theorems.hex_fa.hex_a8.Thm_DualFramesAlt_SatDVR_finrank_le_finrank_span
-- name    : DualFramesAlt.SatDVR.finrank_le_finrank_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:21.722235+00:00
-- url     : https://prove2.me/theorems/faa83849-d86f-4240-9152-b244cf815128
-- title:
--   Sat DVR: finrank le finrank span
-- statement:
--   The Sat DVR construction uses the finrank le finrank span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L46-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L46-L63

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
variable [IsPrincipalIdealRing O]

theorem DualFramesAlt.SatDVR.finrank_le_finrank_span (N : Submodule O (Fin r → O)) :
    Module.finrank O N ≤ Module.finrank K (Submodule.span K (toK O K r '' (N : Set _))) := by sorry
