-- Prove2me | Theorems.hex_f7.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Small_shiftH_eq_tensor_constLine
-- name    : GlobalTheory.CompanionTheory.Ar.Small.shiftH_eq_tensor_constLine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:52:44.290676+00:00
-- url     : https://prove2.me/theorems/f704fe8c-5389-4785-9bd8-98fb127ff409
-- title:
--   Small: shift H eq tensor const Line
-- statement:
--   The Small construction uses the shift H eq tensor const Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ShiftHEqTensorConstLine.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ShiftHEqTensorConstLine.lean#L9-L18

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_75.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopConstantTwist
import Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ShiftHEqTensorConstLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.shiftH_eq_tensor_constLine {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (A : HermLine ι) (t : ℝ) :
    shiftH A t = A.tensor (ReciprocityTheory.ChartRestriction.G.AI.I2.constLine (-t)) := by sorry
