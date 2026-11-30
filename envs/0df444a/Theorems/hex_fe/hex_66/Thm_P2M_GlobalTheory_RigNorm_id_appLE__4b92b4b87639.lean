-- Prove2me | Theorems.hex_fe.hex_66.Thm_P2M_GlobalTheory_RigNorm_id_appLE__4b92b4b87639
-- name    : P2M_GlobalTheory_RigNorm_id_appLE__4b92b4b87639
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:25.095603+00:00
-- url     : https://prove2.me/theorems/fe66a64c-5fa8-5593-8c93-b1a74f3411c0
-- title:
--   P2 M Global Theory Rig Norm id app LE  4b92b4b87639: P2 M Global Theory Rig Norm id app LE  4b92b4b87639
-- statement:
--   The P2 M Global Theory Rig Norm id app LE  4b92b4b87639 construction uses the P2 M Global Theory Rig Norm id app LE  4b92b4b87639 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L72-L74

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

theorem P2M_GlobalTheory_RigNorm_id_appLE__4b92b4b87639 {X : Scheme.{0}} {U V : X.Opens} (e : V ≤ (𝟙 X) ⁻¹ᵁ U) (x : Γ(X, U)) :
    (Scheme.Hom.appLE (𝟙 X) U V e).hom x = (X.presheaf.map (homOfLE e).op).hom x := by sorry

alias «GlobalTheory».«RigNorm».«id_appLE'» := P2M_GlobalTheory_RigNorm_id_appLE__4b92b4b87639
