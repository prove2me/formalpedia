-- Prove2me | Theorems.hex_dd.hex_96.Thm_GroundTheory_PAdicHodge_AnnulusRing_isUnit_of_lowIndex_eq_highIndex
-- name    : GroundTheory.PAdicHodge.AnnulusRing.isUnit_of_lowIndex_eq_highIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:14:21.183568+00:00
-- url     : https://prove2.me/theorems/dd96fc03-13ae-435a-959f-292e300b385d
-- title:
--   Annulus Ring: is Unit of low Index eq high Index
-- statement:
--   The Annulus Ring construction uses the is Unit of low Index eq high Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L307-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L307-L335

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
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]

theorem GroundTheory.PAdicHodge.AnnulusRing.isUnit_of_lowIndex_eq_highIndex {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)] (hα : 0 < α)
    (f : AnnulusRing K (Set.Icc α β)) (hf : f ≠ 0)
    (h : lowIndex f.coeff α = highIndex f.coeff β) : IsUnit f := by sorry
