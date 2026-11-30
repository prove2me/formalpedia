-- Prove2me | Theorems.hex_e1.hex_44.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lw_c_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lw_c_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:59.660792+00:00
-- url     : https://prove2.me/theorems/e1442211-a3f0-5b01-9ba6-0076586aa324
-- title:
--   Pf: lw c le
-- statement:
--   The Pf construction uses the lw c le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofLW.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofLW.lean#L106-L112

import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lw_c_le (hS : Formalism.MainNotions.SizesAt L) : Formalism.MainNotions.G.cG L ≤ 4 / 5 * L.sc.w'' D.R.n := by sorry
