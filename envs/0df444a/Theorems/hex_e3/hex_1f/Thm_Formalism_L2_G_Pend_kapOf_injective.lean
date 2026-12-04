-- Prove2me | Theorems.hex_e3.hex_1f.Thm_Formalism_L2_G_Pend_kapOf_injective
-- name    : Formalism.L2.G.Pend.kapOf_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:42:48.518455+00:00
-- url     : https://prove2.me/theorems/e31fedf6-9883-5fc8-8e32-603ca71d093b
-- title:
--   Pend: kap Of injective
-- statement:
--   The Pend construction uses the kap Of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L53-L59

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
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
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)

theorem Formalism.L2.G.Pend.kapOf_injective (j : ℕ) : Function.Injective (kapOf X pos j) := by sorry
