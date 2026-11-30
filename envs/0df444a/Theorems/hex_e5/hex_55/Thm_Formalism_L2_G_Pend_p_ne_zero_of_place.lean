-- Prove2me | Theorems.hex_e5.hex_55.Thm_Formalism_L2_G_Pend_p_ne_zero_of_place
-- name    : Formalism.L2.G.Pend.p_ne_zero_of_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:30.958027+00:00
-- url     : https://prove2.me/theorems/e555f380-f7e4-58a4-bec4-f66f8216e669
-- title:
--   Pend: p ne zero of place
-- statement:
--   The Pend construction uses the p ne zero of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L191-L201

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} (G : GAtP p)

theorem Formalism.L2.G.Pend.p_ne_zero_of_place (v : Fin G.P.nV) : (p : G.O) ≠ 0 := by sorry
