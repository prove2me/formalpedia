-- Prove2me | Theorems.hex_ec.hex_6b.Thm_GroundTheory_PAdicHodge_Laurent_domSet_finite
-- name    : GroundTheory.PAdicHodge.Laurent.domSet_finite
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:34:36.25048+00:00
-- url     : https://prove2.me/theorems/ec6b3d3f-becf-415d-9f56-0de745f645e8
-- title:
--   Laurent: dom Set finite
-- statement:
--   The Laurent construction uses the dom Set finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaSeries.lean#L285-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaSeries.lean#L285-L286

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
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
open Filter Topology
open GroundTheory.PAdicHodge.Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {a b c : ℤ → K} {ρ : ℝ}
variable (hρ : 0 < ρ) (h : ConvergesAt a ρ) (ha : a ≠ 0)
include hρ h ha

theorem GroundTheory.PAdicHodge.Laurent.domSet_finite : (domSet a ρ).Finite := by sorry
