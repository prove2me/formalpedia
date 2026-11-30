-- Prove2me | Theorems.hex_e0.hex_6b.Thm_P2M_GlobalTheory_RigNorm_map_map__6a221f4ec829
-- name    : P2M_GlobalTheory_RigNorm_map_map__6a221f4ec829
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:47:28.914242+00:00
-- url     : https://prove2.me/theorems/e06ba301-c5d2-5642-b8b4-6b8d2129c3d7
-- title:
--   P2 M Global Theory Rig Norm map map  6a221f4ec829: P2 M Global Theory Rig Norm map map  6a221f4ec829
-- statement:
--   The P2 M Global Theory Rig Norm map map  6a221f4ec829 construction uses the P2 M Global Theory Rig Norm map map  6a221f4ec829 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L83-L86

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

theorem P2M_GlobalTheory_RigNorm_map_map__6a221f4ec829 {X : Scheme.{0}} {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(X, U)) :
    (X.presheaf.map (homOfLE h₁).op).hom ((X.presheaf.map (homOfLE h₂).op).hom x) =
      (X.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by sorry

alias «GlobalTheory».«RigNorm».«map_map'» := P2M_GlobalTheory_RigNorm_map_map__6a221f4ec829
