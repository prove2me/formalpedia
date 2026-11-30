-- Prove2me | Theorems.hex_fd.hex_e7.Thm_P2M_GlobalTheory_RigNorm_appLE_congr__f0b7b3c45a4d
-- name    : P2M_GlobalTheory_RigNorm_appLE_congr__f0b7b3c45a4d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:12.07493+00:00
-- url     : https://prove2.me/theorems/fde7bfe7-b832-59e2-a08e-8ea4e62931ae
-- title:
--   P2 M Global Theory Rig Norm app LE congr  f0b7b3c45a4d: P2 M Global Theory Rig Norm app LE congr  f0b7b3c45a4d
-- statement:
--   The P2 M Global Theory Rig Norm app LE congr  f0b7b3c45a4d construction uses the P2 M Global Theory Rig Norm app LE congr  f0b7b3c45a4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L67-L70

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator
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
noncomputable section
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace

theorem P2M_GlobalTheory_RigNorm_appLE_congr__f0b7b3c45a4d {X Y : Scheme.{0}} {h h' : X ⟶ Y} (H : h = h') {U : Y.Opens} {V : X.Opens}
    (e : V ≤ h ⁻¹ᵁ U) (x : Γ(Y, U)) :
    (h.appLE U V e).hom x = (h'.appLE U V (H ▸ e)).hom x := by sorry

alias «GlobalTheory».«RigNorm».«appLE_congr'» := P2M_GlobalTheory_RigNorm_appLE_congr__f0b7b3c45a4d
