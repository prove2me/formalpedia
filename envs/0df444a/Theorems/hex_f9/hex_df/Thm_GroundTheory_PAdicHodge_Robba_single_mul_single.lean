-- Prove2me | Theorems.hex_f9.hex_df.Thm_GroundTheory_PAdicHodge_Robba_single_mul_single
-- name    : GroundTheory.PAdicHodge.Robba.single_mul_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:46.545154+00:00
-- url     : https://prove2.me/theorems/f9df0016-60ef-4a17-9e8d-9b6f396f6ae1
-- title:
--   Robba: single mul single
-- statement:
--   The Robba construction uses the single mul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L425-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L425-L429

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.single_mul_single (k l : ℤ) (c d : K) : single k c * single l d = single (k + l) (c * d) := by sorry
