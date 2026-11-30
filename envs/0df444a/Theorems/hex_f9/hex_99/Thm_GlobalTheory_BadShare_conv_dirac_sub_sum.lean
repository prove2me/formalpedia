-- Prove2me | Theorems.hex_f9.hex_99.Thm_GlobalTheory_BadShare_conv_dirac_sub_sum
-- name    : GlobalTheory.BadShare.conv_dirac_sub_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:43:45.413432+00:00
-- url     : https://prove2.me/theorems/f9998f38-aff5-49c4-8ffa-33cf28d76602
-- title:
--   Bad Share: conv dirac sub sum
-- statement:
--   The Bad Share construction uses the conv dirac sub sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BadLabelTupleWeightLeBound.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BadLabelTupleWeightLeBound.lean#L12-L22

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExteriorTensorProductConvolutionCalculus
import Definitions.hex_90.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassDivisorBoundStatement
import Definitions.hex_6f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodSquarefreeLabelTuplesWeightGeStatement
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesRepresentationWeightLowerBoundStatement
import Definitions.hex_bc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadLabelTupleWeightLeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare

theorem GlobalTheory.BadShare.conv_dirac_sub_sum {G κ : Type} [Group G] [Fintype G] (s : Finset κ) (a : κ → G → ℂ) (b : G → ℂ) (x : G) :
    conv (dirac - ∑ i ∈ s, a i) b x = b x - ∑ i ∈ s, conv (a i) b x := by sorry
