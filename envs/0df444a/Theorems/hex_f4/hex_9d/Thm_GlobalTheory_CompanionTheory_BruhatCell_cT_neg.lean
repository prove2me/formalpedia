-- Prove2me | Theorems.hex_f4.hex_9d.Thm_GlobalTheory_CompanionTheory_BruhatCell_cT_neg
-- name    : GlobalTheory.CompanionTheory.BruhatCell.cT_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:21:45.281505+00:00
-- url     : https://prove2.me/theorems/f49d0c3b-fbdd-5fd4-ae93-c373c3f97018
-- title:
--   Bruhat Cell: c T neg
-- statement:
--   The Bruhat Cell construction uses the c T neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBlockMatrixTwoByTwoFinEq.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBlockMatrixTwoByTwoFinEq.lean#L69-L71

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]
variable (σ : K →+* K)

theorem GlobalTheory.CompanionTheory.BruhatCell.cT_neg {a b : ℕ} (x : Matrix (Fin a) (Fin b) K) : cT σ (-x) = -cT σ x := by sorry
