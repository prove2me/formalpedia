-- Prove2me | Theorems.hex_e7.hex_f6.Thm_Formalism_L2_G_Pend_w_le
-- name    : Formalism.L2.G.Pend.w_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:38.225001+00:00
-- url     : https://prove2.me/theorems/e7f6d40f-89c5-5cff-a95e-e867c96bf987
-- title:
--   Pend: w le
-- statement:
--   The Pend construction uses the w le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L265-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L265-L268

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.w_le (v : X.Pl) (s : Fin (X.G.P.n' v)) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : X.Fl.w v a s ≤ X.Fl.w v b s := by sorry
