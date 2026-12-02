-- Prove2me | Theorems.hex_eb.hex_d8.Thm_GroundTheory_PAdicHodge_AnnulusRing_lowIndex_eq_highIndex_of_isUnit
-- name    : GroundTheory.PAdicHodge.AnnulusRing.lowIndex_eq_highIndex_of_isUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:31.021338+00:00
-- url     : https://prove2.me/theorems/ebd82611-f4ed-52d5-8a47-d2534a0fb5b7
-- title:
--   Annulus Ring: low Index eq high Index of is Unit
-- statement:
--   The Annulus Ring construction uses the low Index eq high Index of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L56-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L56-L93

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]

theorem GroundTheory.PAdicHodge.AnnulusRing.lowIndex_eq_highIndex_of_isUnit {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)]
    (hα : 0 < α) {f : AnnulusRing K (Set.Icc α β)} (hf : IsUnit f) :
    lowIndex f.coeff α = highIndex f.coeff β := by sorry
