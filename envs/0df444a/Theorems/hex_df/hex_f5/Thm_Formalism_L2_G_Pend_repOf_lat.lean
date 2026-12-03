-- Prove2me | Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
-- name    : Formalism.L2.G.Pend.repOf_lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:33:54.73474+00:00
-- url     : https://prove2.me/theorems/dff5856b-6c37-4e6f-bec6-c25e6bfd0c2d
-- title:
--   Pend: rep Of lat
-- statement:
--   The Pend construction uses the rep Of lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L143-L146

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
variable {p : ℕ} {G : GAtP p} {Fl : Fills G} (Lv : Levels Fl)

theorem Formalism.L2.G.Pend.repOf_lat (h : ∀ j c, (Lv.lev j c).FinClasses) :
    ∀ j (La : Lv.comp j × (Fl.Pj j).Tup), La ∈ repOf Lv h j → (Fl.Pj j).IsLatTup La.2 := by sorry
