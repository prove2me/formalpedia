-- Prove2me | Theorems.hex_fe.hex_88.Thm_Formalism_L2_G_Pend_Wp_le_range
-- name    : Formalism.L2.G.Pend.Wp_le_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:27.952278+00:00
-- url     : https://prove2.me/theorems/fe88dbdc-040f-543d-be6a-925f3112842e
-- title:
--   Pend: Wp le range
-- statement:
--   The Pend construction uses the Wp le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L115-L121

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.L2.G.Pend.Wp_le_range : Formalism.MainNotions.GL3Theta.Wp p ≤ (wToC p).range := by sorry
