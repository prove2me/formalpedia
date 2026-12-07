-- Prove2me | Theorems.hex_e8.hex_15.Thm_GlobalTheory_CompanionTheory_Gunr_TraceDual_traceDualAt
-- name    : GlobalTheory.CompanionTheory.Gunr.TraceDual.traceDualAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:27:25.601613+00:00
-- url     : https://prove2.me/theorems/e815470e-30cb-5d9b-a2f8-7ec89b7a331a
-- title:
--   Trace Dual: trace Dual At
-- statement:
--   The Trace Dual construction uses the trace Dual At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean#L121-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean#L121-L140

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr GlobalTheory.CompanionTheory.Gunr.TraceDual
open NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Gunr.TraceDual.traceDualAt : TraceDualAt := by sorry
