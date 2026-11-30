-- Prove2me | Theorems.hex_f7.hex_88.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_of_gaussNorm
-- name    : GroundTheory.PAdicHodge.Laurent.UCauchy.of_gaussNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:17.907524+00:00
-- url     : https://prove2.me/theorems/f7889c8d-3b3f-4acd-abef-a1377f2ace91
-- title:
--   UCauchy: of gauss Norm
-- statement:
--   The UCauchy construction uses the of gauss Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L186-L190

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
variable {x : ℕ → ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.UCauchy.of_gaussNorm (hρ : 0 < ρ) (hconv : ∀ j, ConvergesAt (x (j + 1) - x j) ρ)
    (hδ : Tendsto (fun j => gaussNorm (x (j + 1) - x j) ρ) atTop (𝓝 0)) : UCauchy x ρ := by sorry
