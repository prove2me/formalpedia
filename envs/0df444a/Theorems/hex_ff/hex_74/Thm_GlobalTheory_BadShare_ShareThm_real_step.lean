-- Prove2me | Theorems.hex_ff.hex_74.Thm_GlobalTheory_BadShare_ShareThm_real_step
-- name    : GlobalTheory.BadShare.ShareThm.real_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:06:29.239955+00:00
-- url     : https://prove2.me/theorems/ff74dbb9-6f7d-592c-865f-2d0432896ad3
-- title:
--   Share Thm: real step
-- statement:
--   The Share Thm construction uses the real step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BadRowsShareBoundTwoPrimes.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BadRowsShareBoundTwoPrimes.lean#L14-L42

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculusStatement
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExteriorTensorProductConvolutionCalculusStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_67.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentralStatement
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadLabelTupleWeightLeBoundStatement
import Definitions.hex_f2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankRangeLeSumThreeComplementsStatement
import Definitions.hex_c3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadRowsShareBoundTwoPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.ShareThm

theorem GlobalTheory.BadShare.ShareThm.real_step (ep x w₁ w₂ W₁ W₂ D D₀ D₁ D₂ : ℝ) (h0 : 0 ≤ ep) (h1 : ep < 1) (hD : 0 ≤ D)
    (hall : |D - x| ≤ ep * x) (h₁ : |D₁ - w₁ * x| ≤ ep * (w₁ * x)) (h₂ : |D₂ - w₂ * x| ≤ ep * (w₂ * x))
    (hw₁ : w₁ ≤ W₁) (hw₂ : w₂ ≤ W₂) (hs : D ≤ D₀ + D₁ + D₂) :
    (1 - (1 + ep) / (1 - ep) * (max 0 W₁ + max 0 W₂)) * D ≤ D₀ := by sorry
