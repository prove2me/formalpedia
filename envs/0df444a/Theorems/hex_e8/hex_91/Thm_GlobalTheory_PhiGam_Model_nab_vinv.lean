-- Prove2me | Theorems.hex_e8.hex_91.Thm_GlobalTheory_PhiGam_Model_nab_vinv
-- name    : GlobalTheory.PhiGam.Model.nab_vinv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:17.675317+00:00
-- url     : https://prove2.me/theorems/e8912f2e-d524-47c8-9532-4ba6df4f94e6
-- title:
--   Model: nab vinv
-- statement:
--   The Model construction uses the nab vinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L159-L162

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
variable {k : Type} [Field k]

theorem GlobalTheory.PhiGam.Model.nab_vinv : nab (lin (gA k)) (vv k)⁻¹ = (vv k)⁻¹ := by sorry
