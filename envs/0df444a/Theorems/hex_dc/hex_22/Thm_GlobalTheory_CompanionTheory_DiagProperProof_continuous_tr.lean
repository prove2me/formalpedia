-- Prove2me | Theorems.hex_dc.hex_22.Thm_GlobalTheory_CompanionTheory_DiagProperProof_continuous_tr
-- name    : GlobalTheory.CompanionTheory.DiagProperProof.continuous_tr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:36:22.149478+00:00
-- url     : https://prove2.me/theorems/dc223dc9-bf0a-53ba-aa1b-3c1319d0ac57
-- title:
--   Diag Proper Proof: continuous tr
-- statement:
--   The Diag Proper Proof construction uses the continuous tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L73-L77

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _

theorem GlobalTheory.CompanionTheory.DiagProperProof.continuous_tr (z : Fin n → ℂ) (i : Fin n) : Continuous (tr z i) := by sorry
