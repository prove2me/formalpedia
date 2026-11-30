-- Prove2me | Theorems.hex_ef.hex_0a.Thm_GlobalTheory_CompanionTheory_MultOne_WeightSumTopTypes_domC_eq
-- name    : GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.domC_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:11:57.405978+00:00
-- url     : https://prove2.me/theorems/ef0acf2b-36a5-5b7a-8a3e-fc471fbef731
-- title:
--   Weight Sum Top Types: dom C eq
-- statement:
--   The Weight Sum Top Types construction uses the dom C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/N2TopReal.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/N2TopReal.lean#L67-L79

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
import Definitions.hex_9a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_N2TopReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.MultOne.WeightSumTopTypes.domC_eq {y z : Fin n → ℝ} (hz : StrictAnti z) {w : Equiv.Perm (Fin n)} (h : z = y ∘ w) : domC y = z := by sorry
