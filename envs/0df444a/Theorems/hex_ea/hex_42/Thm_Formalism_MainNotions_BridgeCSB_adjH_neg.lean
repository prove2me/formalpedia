-- Prove2me | Theorems.hex_ea.hex_42.Thm_Formalism_MainNotions_BridgeCSB_adjH_neg
-- name    : Formalism.MainNotions.BridgeCSB.adjH_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:00.570425+00:00
-- url     : https://prove2.me/theorems/ea42cc98-203e-503a-92c8-503c1b51b9cb
-- title:
--   Bridge CSB: adj H neg
-- statement:
--   The Bridge CSB construction uses the adj H neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L524-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L524-L525

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}

theorem Formalism.MainNotions.BridgeCSB.adjH_neg (X : Mat k r) : adjH (-X) = -adjH X := by sorry
