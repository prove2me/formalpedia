-- Prove2me | Theorems.hex_ee.hex_64.Thm_GlobalTheory_PhiGam_Model_condC_model
-- name    : GlobalTheory.PhiGam.Model.condC_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:15.39985+00:00
-- url     : https://prove2.me/theorems/ee64de3f-c03f-4283-84b1-5bea089a32ee
-- title:
--   Model: cond C model
-- statement:
--   The Model construction uses the cond C model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L341-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L341-L342

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam

theorem GlobalTheory.PhiGam.Model.condC_model (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ZMod n) :
    CondC ((modModel p n).γ i) (lat (ZMod p) (-1)) := by sorry
