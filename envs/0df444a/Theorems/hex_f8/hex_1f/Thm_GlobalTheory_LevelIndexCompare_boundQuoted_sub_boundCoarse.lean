-- Prove2me | Theorems.hex_f8.hex_1f.Thm_GlobalTheory_LevelIndexCompare_boundQuoted_sub_boundCoarse
-- name    : GlobalTheory.LevelIndexCompare.boundQuoted_sub_boundCoarse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:37.735727+00:00
-- url     : https://prove2.me/theorems/f81f3dbb-70e4-58e9-ac24-33b694b4e0cb
-- title:
--   Level Index Compare: bound Quoted sub bound Coarse
-- statement:
--   The Level Index Compare construction uses the bound Quoted sub bound Coarse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L373-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L373-L379

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.LevelIndexCompare.boundQuoted_sub_boundCoarse (w : D.what₂.places.Pl) :
    boundQuoted_vp D u w - boundCoarse_vp D u w = (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w,
      (((D.fm u).bTop ((D.fm u).tauOf w v) : ℝ) + 1) := by sorry
