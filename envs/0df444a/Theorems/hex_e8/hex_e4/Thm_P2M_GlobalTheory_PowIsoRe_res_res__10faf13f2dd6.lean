-- Prove2me | Theorems.hex_e8.hex_e4.Thm_P2M_GlobalTheory_PowIsoRe_res_res__10faf13f2dd6
-- name    : P2M_GlobalTheory_PowIsoRe_res_res__10faf13f2dd6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:31:33.204486+00:00
-- url     : https://prove2.me/theorems/e8e420b1-2cd5-4960-aeee-98b0cd8a60f8
-- title:
--   P2 M Global Theory Pow Iso Re res res  10faf13f2dd6: P2 M Global Theory Pow Iso Re res res  10faf13f2dd6
-- statement:
--   The P2 M Global Theory Pow Iso Re res res  10faf13f2dd6 construction uses the P2 M Global Theory Pow Iso Re res res  10faf13f2dd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerIsoReindexedCharts.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerIsoReindexedCharts.lean#L45-L47

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_d6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerIsoReindexedCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
open GlobalTheory GlobalTheory.PowIsoRe

theorem P2M_GlobalTheory_PowIsoRe_res_res__10faf13f2dd6 {X : Scheme.{0}} {U V V' W : X.Opens} (x : Γ(X, U)ˣ) (e1 : W ≤ V) (e2 : V ≤ U)
    (e3 : W ≤ V') (e4 : V' ≤ U) : res e1 (res e2 x) = res e3 (res e4 x) := by sorry

alias «GlobalTheory».«PowIsoRe».«res_res'» := P2M_GlobalTheory_PowIsoRe_res_res__10faf13f2dd6
