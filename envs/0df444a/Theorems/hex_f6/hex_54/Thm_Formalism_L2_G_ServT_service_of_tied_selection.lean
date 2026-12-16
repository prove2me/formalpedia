-- Prove2me | Theorems.hex_f6.hex_54.Thm_Formalism_L2_G_ServT_service_of_tied_selection
-- name    : Formalism.L2.G.ServT.service_of_tied_selection
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:43:32.357723+00:00
-- url     : https://prove2.me/theorems/f6540207-a121-5603-8565-761d48a8cce0
-- title:
--   Serv T: service of tied selection
-- statement:
--   The Serv T construction uses the service of tied selection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServiceOfTiedSelection.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServiceOfTiedSelection.lean#L36-L38

import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Definitions.hex_56.hex_0c.Def_Formalism_LocalToGlobal_GroupLattices_ServiceOfTiedSelection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2

theorem Formalism.L2.G.ServT.service_of_tied_selection {𝒞 : FamClass} (sel : TSel 𝒞) (h : ServT 𝒞 sel) : SumOverPrimesHypotheses 𝒞 := by sorry
