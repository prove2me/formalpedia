-- Prove2me | Theorems.hex_ff.hex_7f.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_mul
-- name    : PositivityTheory.Xgn.TestGroupPoint.cubN_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:29:53.111393+00:00
-- url     : https://prove2.me/theorems/ff7fe779-fa4f-4023-8e43-f588b83bf4dc
-- title:
--   Test Group Point: cub N mul
-- statement:
--   The Test Group Point construction uses the cub N mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CubNMulOfPow.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CubNMulOfPow.lean#L34-L41

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
import Theorems.hex_3c.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cubN_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}

theorem PositivityTheory.Xgn.TestGroupPoint.cubN_mul (h : IsCub θ) (N M : ℕ) (y x : A) :
    cubN θ (N * M) 1 y x = cubN θ N 1 (y ^ M) x * cubN θ M 1 y x ^ N := by sorry
