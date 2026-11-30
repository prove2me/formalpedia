-- Prove2me | Theorems.hex_f9.hex_ad.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt
-- name    : GroundTheory.PAdicHodge.Laurent.UCauchy.convergesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:52.984585+00:00
-- url     : https://prove2.me/theorems/f9adbfde-477c-4efd-a49e-dc47356bcaac
-- title:
--   UCauchy: converges At
-- statement:
--   The UCauchy construction uses the converges At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L170-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L170-L184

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

theorem GroundTheory.PAdicHodge.Laurent.UCauchy.convergesAt (hρ : 0 < ρ) (h : UCauchy x ρ) (hx : ∀ k, ConvergesAt (x k) ρ) :
    ConvergesAt (limSeq x) ρ := by sorry
