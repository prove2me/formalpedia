-- Prove2me | Theorems.hex_f3.hex_34.Thm_GlobalTheory_RigNorm_glue_units
-- name    : GlobalTheory.RigNorm.glue_units
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:07:09.681334+00:00
-- url     : https://prove2.me/theorems/f3347c1e-0e95-5154-bec7-7f9210d6ad84
-- title:
--   Rig Norm: glue units
-- statement:
--   The Rig Norm construction uses the glue units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLineBundlePowerIsoGenerator.lean#L13-L36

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

theorem GlobalTheory.RigNorm.glue_units {T : Scheme.{0}} {I : Type} (W : I → T.Opens) (hW : ∀ x : T, ∃ i, x ∈ W i)
    (u : ∀ i, Γ(T, W i)ˣ)
    (hu : ∀ i j, res (inf_le_left : W i ⊓ W j ≤ W i) (u i) = res (inf_le_right : W i ⊓ W j ≤ W j) (u j)) :
    ∃ v : Γ(T, ⊤)ˣ, ∀ i, res (le_top : W i ≤ ⊤) v = u i := by sorry
