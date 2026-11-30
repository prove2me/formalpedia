-- Prove2me | Theorems.hex_e1.hex_71.Thm_GroundTheory_PAdicHodge_convergesAt_of_norm_le
-- name    : GroundTheory.PAdicHodge.convergesAt_of_norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:21:19.310105+00:00
-- url     : https://prove2.me/theorems/e171bebc-ba43-4fd3-892c-49454fe67ec1
-- title:
--   PAdic Hodge: converges At of norm le
-- statement:
--   The PAdic Hodge construction uses the converges At of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L108-L114

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem GroundTheory.PAdicHodge.convergesAt_of_norm_le {a b : ℤ → K} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ n, ‖a n‖ ≤ ‖b n‖)
    (hb : ConvergesAt b ρ) : ConvergesAt a ρ ∧ gaussNorm a ρ ≤ gaussNorm b ρ := by sorry
