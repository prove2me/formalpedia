-- Prove2me | Theorems.hex_f8.hex_61.Thm_GlobalTheory_CompanionTheory_PrimalIntC_pS_mono
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.pS_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:48.353678+00:00
-- url     : https://prove2.me/theorems/f86172d6-fbd9-5c50-bc4d-41f22a5a439f
-- title:
--   Primal Int C: p S mono
-- statement:
--   The Primal Int C construction uses the p S mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L286-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L286-L296

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC

theorem GlobalTheory.CompanionTheory.PrimalIntC.pS_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ} (hNM : N ≤ M)
    (f : SchwartzMap E ℂ) : pS N f ≤ pS M f := by sorry
