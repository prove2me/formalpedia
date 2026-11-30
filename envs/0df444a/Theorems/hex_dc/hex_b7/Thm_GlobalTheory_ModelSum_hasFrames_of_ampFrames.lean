-- Prove2me | Theorems.hex_dc.hex_b7.Thm_GlobalTheory_ModelSum_hasFrames_of_ampFrames
-- name    : GlobalTheory.ModelSum.hasFrames_of_ampFrames
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:35:44.324329+00:00
-- url     : https://prove2.me/theorems/dcb77932-bce3-4be2-818d-5f0cfb1c87f2
-- title:
--   Model Sum: has Frames of amp Frames
-- statement:
--   The Model Sum construction uses the has Frames of amp Frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HasFramesOfAmpFrames.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HasFramesOfAmpFrames.lean#L54-L59

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ModelSum
variable {Z : Scheme.{0}} {G : Over Z} {L : LB G.left} {N : ℕ}

theorem GlobalTheory.ModelSum.hasFrames_of_ampFrames (F : AmpFrames G L N) : HasFrames G L N F.A F.n F.r F.s := by sorry
