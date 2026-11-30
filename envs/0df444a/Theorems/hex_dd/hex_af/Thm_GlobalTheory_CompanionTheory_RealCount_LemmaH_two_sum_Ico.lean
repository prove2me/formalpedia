-- Prove2me | Theorems.hex_dd.hex_af.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_two_sum_Ico
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.two_sum_Ico
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:01:12.164252+00:00
-- url     : https://prove2.me/theorems/ddaf8fe6-4ef0-50c2-b1ed-c097d8576ff2
-- title:
--   Lemma H: two sum Ico
-- statement:
--   The Lemma H construction uses the two sum Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L8-L15

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.two_sum_Ico (a d : ℕ) :
    2 * ∑ i ∈ Finset.Ico a (a + d), (i : ℝ) = d * (2 * a + d - 1) := by sorry
