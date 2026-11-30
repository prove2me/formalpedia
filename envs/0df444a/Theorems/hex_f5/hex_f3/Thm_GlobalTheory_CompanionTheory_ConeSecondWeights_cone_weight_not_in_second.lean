-- Prove2me | Theorems.hex_f5.hex_f3.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_cone_weight_not_in_second
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.cone_weight_not_in_second
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:01.184799+00:00
-- url     : https://prove2.me/theorems/f5f3aa9c-9fba-5e83-8a0e-f8ca483cb9e6
-- title:
--   Cone Second Weights: cone weight not in second
-- statement:
--   The Cone Second Weights construction uses the cone weight not in second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L229-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L229-L268

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.cone_weight_not_in_second : ConeWeightsNotSecondType := by sorry
