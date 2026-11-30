-- Prove2me | Theorems.hex_f7.hex_be.Thm_Formalism_L2_G_Pend_logF_map
-- name    : Formalism.L2.G.Pend.logF_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:51:31.676681+00:00
-- url     : https://prove2.me/theorems/f7be1901-d863-4714-9f73-5ee45e64617c
-- title:
--   Pend: log F map
-- statement:
--   The Pend construction uses the log F map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L231-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L231-L237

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
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}

theorem Formalism.L2.G.Pend.logF_map : PowerSeries.map (k0ToC p) (Formalism.MainNotions.FormalGroupSystem.logF p) = Formalism.MainNotions.GL3Theta.logF p := by sorry
