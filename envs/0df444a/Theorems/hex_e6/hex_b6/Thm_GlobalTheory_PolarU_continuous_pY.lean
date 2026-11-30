-- Prove2me | Theorems.hex_e6.hex_b6.Thm_GlobalTheory_PolarU_continuous_pY
-- name    : GlobalTheory.PolarU.continuous_pY
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:15:35.940862+00:00
-- url     : https://prove2.me/theorems/e6b6cd96-b001-41a2-9d20-5c702fada4b5
-- title:
--   Polar U: continuous p Y
-- statement:
--   The Polar U construction uses the continuous p Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousExptPY.lean#L22-L25

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
variable {p q : ℕ}

theorem GlobalTheory.PolarU.continuous_pY : Continuous (pY : (Fin p → Fin q → ℂ) → Mat p q) := by sorry
