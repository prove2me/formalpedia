-- Prove2me | Theorems.hex_fa.hex_fb.Thm_Formalism_L2_G_Pend_weight_update_at_place
-- name    : Formalism.L2.G.Pend.weight_update_at_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:17:43.991867+00:00
-- url     : https://prove2.me/theorems/fafb87ab-f112-5f11-b070-b82e3b01f108
-- title:
--   Pend: weight update at place
-- statement:
--   The Pend construction uses the weight update at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L249-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L249-L254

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.weight_update_at_place : ∀ v j (La : X.Lt j) (La' : X.Lt (j + 1))
    (L'' : Submodule ((X.Pj j).W (X.vJ j v)) (Fin ((X.Pj j).m + 1) → (X.Pj j).Qq (X.vJ j v))),
    aw X v j (La.1, Function.update La.2 (X.vJ j v) L'') La' = aw X v j La La' := by sorry
