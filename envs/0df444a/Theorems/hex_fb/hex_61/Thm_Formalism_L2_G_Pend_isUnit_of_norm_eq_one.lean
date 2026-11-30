-- Prove2me | Theorems.hex_fb.hex_61.Thm_Formalism_L2_G_Pend_isUnit_of_norm_eq_one
-- name    : Formalism.L2.G.Pend.isUnit_of_norm_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:17:46.401659+00:00
-- url     : https://prove2.me/theorems/fb61a109-a2b7-56ee-bdee-563710994170
-- title:
--   Pend: is Unit of norm eq one
-- statement:
--   The Pend construction uses the is Unit of norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L221-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L221-L229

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

theorem Formalism.L2.G.Pend.isUnit_of_norm_eq_one {x : WW p} (h : ‖wToC p x‖ = 1) : IsUnit x := by sorry
