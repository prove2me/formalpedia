-- Prove2me | Theorems.hex_e4.hex_e8.Thm_PI_SqPairLocal_cj_cj
-- name    : PI.SqPairLocal.cj_cj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T21:31:32.805065+00:00
-- url     : https://prove2.me/theorems/e4e88ef3-2255-4a3a-a94e-ae46b2e1a90a
-- title:
--   Sq Pair Local: cj cj
-- statement:
--   The Sq Pair Local construction uses the cj cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/IsMaximalComapCj.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/IsMaximalComapCj.lean#L90-L95

import Mathlib
import Definitions.hex_77.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOfSteps
import Definitions.hex_1c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_IsMaximalComapCj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.SqPairLocal
open PI.SqPair Formalism.L2.PairingIndexBounds.Eq.SqG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}

theorem PI.SqPairLocal.cj_cj (x : 𝓞 E) : cj E (cj E x) = x := by sorry
