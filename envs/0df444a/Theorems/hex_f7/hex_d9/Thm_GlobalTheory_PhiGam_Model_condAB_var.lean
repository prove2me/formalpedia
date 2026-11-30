-- Prove2me | Theorems.hex_f7.hex_d9.Thm_GlobalTheory_PhiGam_Model_condAB_var
-- name    : GlobalTheory.PhiGam.Model.condAB_var
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:08:00.728566+00:00
-- url     : https://prove2.me/theorems/f7d964d6-36ad-4d8e-88a4-fdbc84eee0bd
-- title:
--   Model: cond AB var
-- statement:
--   The Model construction uses the cond AB var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L432-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L432-L447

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

theorem GlobalTheory.PhiGam.Model.condAB_var (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod n → ℤ) :
    CondAB (modModel p n).φ (fun i => a i - p * a (i - 1)) (fun i => p * a (i - 1) - a i)
      (fun i => lat (ZMod p) (a i)) := by sorry
