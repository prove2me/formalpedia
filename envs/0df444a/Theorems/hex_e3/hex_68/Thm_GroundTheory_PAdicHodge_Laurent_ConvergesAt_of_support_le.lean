-- Prove2me | Theorems.hex_e3.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_support_le
-- name    : GroundTheory.PAdicHodge.Laurent.ConvergesAt.of_support_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:52.174292+00:00
-- url     : https://prove2.me/theorems/e368d51f-77bb-4b9a-af48-0d17168c7b2c
-- title:
--   Converges At: of support le
-- statement:
--   The Converges At construction uses the of support le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L50-L54

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.ConvergesAt.of_support_le {N : ℤ} (hsupp : ∀ n, N < n → a n = 0) (h : ConvergesAt a ρ)
    (hρ : 0 < ρ) {ρ' : ℝ} (hle : ρ ≤ ρ') : ConvergesAt a ρ' := by sorry
